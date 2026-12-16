module

public import Li2Project.Orbit.Flow
public import Li2Project.Orbit.PrimeAction
public import Li2Project.Orbit.Blocks

/-!
Simultaneous polynomial motion on all rational dilogarithm and Kummer
blocks. The Taylor formula is applied only to the original coordinates.
The extension to arbitrary words uses polynomial substitution and density.
-/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence

theorem preserves_polynomial_curve {ι : Type} {x : ι → ℂ} (y : ℂ → ι → ℂ)
    (hp : ∀ i, ∃ p : Polynomial ℂ, ∀ t, p.eval t = y t i)
    (h : ∀ n : ℕ, Preserves x (y n)) (t : ℂ) : Preserves x (y t) := by
  intro f hf
  have H (g : MvPolynomial ι qbar) :
      ∃ p : Polynomial ℂ, ∀ u : ℂ, p.eval u = MvPolynomial.aeval (y u) g := by
    induction g using MvPolynomial.induction_on with
    | C c => exact ⟨Polynomial.C (c : ℂ), fun _ => by
        rw [Polynomial.eval_C, MvPolynomial.aeval_C]; rfl⟩
    | add p q hp hq =>
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hq
      exact ⟨a+b,fun u => by rw [Polynomial.eval_add,ha,hb,map_add]⟩
    | mul_X p i ha =>
      obtain ⟨a,ha⟩ := ha
      obtain ⟨b,hb⟩ := hp i
      exact ⟨a*b,fun u => by rw [Polynomial.eval_mul,ha,hb,map_mul,MvPolynomial.aeval_X]⟩
  obtain ⟨p,he⟩ := H f
  have hz : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨n,rfl⟩
    exact (he _).trans (h n f hf)
  rw [← he,hz,Polynomial.eval_zero]

namespace PrimeOrbit

abbrev Point := {q : ℚ // q ≠ 0 ∧ q ≠ 1}

inductive Coord
  | pi
  | tate
  | prime (r : Nat.Primes)
  | A (q : Point)
  | B (q : Point)
  | L (q : Point)

def values : Coord → ℂ
  | .pi => piC
  | .tate => tatePeriod
  | .prime r => base (some r)
  | .A q => Complex.log q.val
  | .B q => logB q.val
  | .L q => li2 q.val

/-- Formula (1) with the value of 1/2 supplied in the coefficient ring. -/
def formula {R : Type} [CommRing R] (p : Nat.Primes) (half t : R) (v : Coord → R) :
    Coord → R
  | .pi => v .pi
  | .tate => v .tate
  | .prime r => v (.prime r) + t * (if p = r then 1 else 0)
  | .A q => v (.A q) + t * vp p q.val
  | .B q => v (.B q) - t * vp p (1-q.val)
  | .L q => v (.L q) + t * vp p q.val * v (.B q) -
      half * t^2 * vp p q.val * vp p (1-q.val)

theorem map_formula {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (p : Nat.Primes) (half t : R) (v : Coord → R) (i : Coord) :
    f (formula p half t v i) = formula p (f half) (f t) (fun j => f (v j)) i := by
  cases i <;> simp [formula,apply_ite f]

def move (p : Nat.Primes) (t : ℂ) (v : Coord → ℂ) := formula p (1/2) t v

theorem move_block (p : Nat.Primes) (t : ℂ) (v : Coord → ℂ) (q : Point) :
    let P (x : Coord → ℂ) := UT3.period (x .tate) (x (.A q)) (x (.B q)) (x (.L q))
    P (move p t v) = P v * (UT3.primeShift p q.val t).matrix := by
  dsimp only
  rw [UT3.primeShift, UT3.period_shift]
  simp only [move,formula]
  congr 1
  ring

theorem move_log (p r : Nat.Primes) (t : ℂ) (v : Coord → ℂ) :
    let K (x : Coord → ℂ) := UT3.logPeriod (x .tate) (x (.prime r))
    K (move p t v) = K v * UT3.kummer ⟨t * (if p = r then 1 else 0),0,0⟩ := by
  dsimp only
  rw [UT3.logPeriod_mul]
  rfl

variable {p : Nat.Primes} {D : CDer}

theorem fixed_tate (h : PrimeAction p D) : D tatePeriod = 0 := Period.deriv_tate h.1.1

private theorem prime_second_zero (h : PrimeAction p D) (r : Nat.Primes) :
    D (D (base (some r))) = 0 := by
  rw [h.1.2]
  split <;> simp only [Derivation.map_one_eq_zero, map_zero]

theorem third_zero (h : PrimeAction p D) (i : Coord) : D (D (D (values i))) = 0 := by
  cases i with
  | pi => rw [values, h.1.1, map_zero, map_zero]
  | tate => rw [values, fixed_tate h, map_zero, map_zero]
  | prime r => rw [values, prime_second_zero h, map_zero]
  | A q => rw [values, h.1.log_rat q.property.1, D.map_intCast, map_zero]
  | B q => rw [values, h.1.log_complement q.property.2, map_neg, D.map_intCast, neg_zero, map_zero]
  | L q =>
    rw [values,h.2 _ q.property.1 q.property.2,deriv_int_mul,h.1.log_complement q.property.2,
      deriv_int_mul,map_neg,D.map_intCast]
    simp

theorem move_taylor (h : PrimeAction p D) (t : ℂ) :
    move p t values = fun i => values i + D (values i) * t + D (D (values i)) / 2 * t^2 := by
  funext i
  cases i with
  | pi => simp only [move, formula, values, h.1.1, map_zero, zero_div, zero_mul, add_zero]
  | tate => simp only [move, formula, values, fixed_tate h, map_zero, zero_div, zero_mul, add_zero]
  | prime r =>
    rw [move, formula, values, prime_second_zero h, h.1.2, zero_div, zero_mul, add_zero, mul_comm t]
  | A q =>
    rw [move, formula, values, h.1.log_rat q.property.1, D.map_intCast,
      zero_div, zero_mul, add_zero, mul_comm t]
  | B q =>
    rw [move, formula, values, h.1.log_complement q.property.2, map_neg, D.map_intCast,
      neg_zero, zero_div, zero_mul, add_zero, neg_mul, sub_eq_add_neg, mul_comm t]
  | L q =>
    simp only [move,formula,values,h.2 _ q.property.1 q.property.2,deriv_int_mul,
      h.1.log_complement q.property.2]
    ring

theorem move_preserves (h : PrimeAction p D) (t : ℂ) : Preserves values (move p t values) := by
  rw [move_taylor h]
  exact preserves_flow D values (third_zero h) t

theorem move_nat {v w : Coord → ℂ} (h : Preserves v w) (p : Nat.Primes) (n : ℕ) :
    Preserves (move p n v) (move p n w) := by
  let f := formula p (MvPolynomial.C (1/2 : qbar)) (MvPolynomial.C (n : qbar)) MvPolynomial.X
  have he (x : Coord → ℂ) (i : Coord) :
      MvPolynomial.aeval x (f i) = move p n x i := by
    change (MvPolynomial.aeval x).toRingHom (formula p _ _ _ i) = _
    rw [map_formula]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X,map_div₀,map_one,map_ofNat,map_natCast]
    rfl
  exact h.coordinates f (he v) (he w)

/-- Each prime motion preserves the entire locus of relations of the initial point. -/
theorem move_stable (h : PrimeAction p D) {v : Coord → ℂ} (hv : Preserves values v) (t : ℂ) :
    Preserves values (move p t v) := by
  apply preserves_polynomial_curve (fun s => move p s v) _
    (fun n => (move_preserves h n).trans (move_nat hv p n)) t
  intro i
  refine ⟨formula p (Polynomial.C (1/2 : ℂ)) Polynomial.X (fun j => Polynomial.C (v j)) i, ?_⟩
  intro u
  change Polynomial.evalRingHom u (formula p _ _ _ i) = _
  rw [map_formula]
  simp [move]

end PrimeOrbit
end Li2Project
