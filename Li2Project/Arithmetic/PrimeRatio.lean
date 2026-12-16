module

public import Li2Project.Arithmetic.OddPrime
import Mathlib.NumberTheory.Bertrand

/-!
For odd primes p < q < 2p the commutator at (p,q) acts by −1 on
L(p/q) and by zero on every other such ratio and on all L(1/s).
Evenness of the gaps is what rules out cross terms.
-/

@[expose] public noncomputable section

namespace Li2Project

abbrev PrimeRatio := {a : OddPrime × OddPrime //
  a.1.val.val < a.2.val.val ∧ a.2.val.val < 2 * a.1.val.val}

namespace PrimeRatio

abbrev num (x : PrimeRatio) : OddPrime := x.val.1
abbrev den (x : PrimeRatio) : OddPrime := x.val.2
def arg (x : PrimeRatio) : ℚ := (x.num.val.val : ℚ) / x.den.val.val
def gap (x : PrimeRatio) : ℕ := x.den.val.val - x.num.val.val

theorem lt (x : PrimeRatio) : x.num.val.val < x.den.val.val := x.property.1
theorem lt_double (x : PrimeRatio) : x.den.val.val < 2 * x.num.val.val := x.property.2
theorem ne (x : PrimeRatio) : x.num ≠ x.den :=
  fun h => x.lt.ne (congrArg (fun p : OddPrime => p.val.val) h)

theorem arg_pos (x : PrimeRatio) : 0 < x.arg :=
  div_pos (by exact_mod_cast x.num.val.property.pos) (by exact_mod_cast x.den.val.property.pos)

theorem arg_lt_one (x : PrimeRatio) : x.arg < 1 :=
  (div_lt_one (by exact_mod_cast x.den.val.property.pos : 0 < (x.den.val.val : ℚ))).mpr
    (by exact_mod_cast x.lt)

theorem one_half_lt_arg (x : PrimeRatio) : 1/2 < x.arg := by
  rw [arg, div_lt_div_iff₀ (by norm_num) (by exact_mod_cast x.den.val.property.pos),
    one_mul, mul_comm _ (2 : ℚ)]
  exact_mod_cast x.lt_double

theorem exists_den (p : OddPrime) : ∃ x : PrimeRatio, x.num = p := by
  obtain ⟨q,hq,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul _ p.val.property.ne_zero
  have hp := oddPrime_gt_two p
  have hn : q ≠ 2 * p.val.val :=
    fun h => Nat.not_prime_mul (by decide) (by omega) (h ▸ hq)
  exact ⟨⟨(p,⟨⟨q,hq⟩,by dsimp; omega⟩), hlo, lt_of_le_of_ne hhi hn⟩, rfl⟩

theorem unbounded (n : ℕ) : ∃ x : PrimeRatio, n < x.num.val.val := by
  obtain ⟨p,hn,hp⟩ := Nat.exists_infinite_primes (n+3)
  obtain ⟨x,hx⟩ := exists_den ⟨⟨p,hp⟩, by dsimp; omega⟩
  refine ⟨x,?_⟩
  rw [hx]
  change n < p
  omega

theorem infinite : Infinite PrimeRatio := by
  refine ⟨fun _ => ?_⟩
  obtain ⟨n,hn⟩ := (Set.finite_range fun x : PrimeRatio => x.num.val.val).bddAbove
  obtain ⟨x,hx⟩ := unbounded n
  exact hx.not_ge (hn (Set.mem_range_self x))

private theorem vp_even (p : OddPrime) {n : ℕ} (he : 2 ∣ n) (hn : n < 2 * p.val.val) :
    vp p.val (n : ℚ) = 0 := by
  rw [vp, padicValRat.of_nat]
  suffices padicValNat p.val.val n = 0 by rw [this, Int.ofNat_zero]
  rw [padicValNat.eq_zero_iff]
  by_cases h : n = 0
  · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr (fun hd => hn.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h) ?_)))
  exact ((Nat.coprime_primes Nat.prime_two p.val.property).mpr p.property.symm).mul_dvd_of_dvd_of_dvd
    he hd

theorem vp_arg (p : OddPrime) (x : PrimeRatio) :
    vp p.val x.arg = (if p = x.num then 1 else 0) - (if p = x.den then 1 else 0) := by
  rw [arg, div_eq_mul_inv, vp_mul _ (by exact_mod_cast x.num.val.property.ne_zero)
    (inv_ne_zero (by exact_mod_cast x.den.val.property.ne_zero)), vp_inv, ← sub_eq_add_neg]
  simp [vp_prime, Subtype.val_inj]

theorem vp_complement (p : OddPrime) (x : PrimeRatio) :
    vp p.val (1 - x.arg) = vp p.val (x.gap : ℚ) - (if p = x.den then 1 else 0) := by
  have hd : (x.den.val.val : ℚ) ≠ 0 := by exact_mod_cast x.den.val.property.ne_zero
  have hg : (x.gap : ℚ) ≠ 0 := by exact_mod_cast Nat.sub_ne_zero_of_lt x.lt
  rw [arg, one_sub_div hd, ← Nat.cast_sub x.lt.le, div_eq_mul_inv]
  change vp p.val ((x.gap : ℚ) * (x.den.val.val : ℚ)⁻¹) = _
  rw [vp_mul _ hg (inv_ne_zero hd), vp_inv, ← sub_eq_add_neg]
  simp [vp_prime, Subtype.val_inj]

theorem gap_even (x : PrimeRatio) : 2 ∣ x.gap := by
  obtain ⟨r,hr⟩ := x.num.val.property.odd_of_ne_two x.num.property
  obtain ⟨s,hs⟩ := x.den.val.property.odd_of_ne_two x.den.property
  exact ⟨s-r, by unfold gap; omega⟩

private theorem cross_zero (p q : OddPrime) (h : p.val.val < 2 * q.val.val)
    (x : PrimeRatio) : vp p.val x.arg * vp q.val (x.gap : ℚ) = 0 := by
  by_cases e : p = x.num ∨ p = x.den
  · refine mul_eq_zero_of_right _ (vp_even q x.gap_even ?_)
    have h₁ := x.lt_double
    unfold gap
    rcases e with rfl|rfl <;> omega
  · obtain ⟨h₁,h₂⟩ := not_or.mp e
    simp [vp_arg, h₁, h₂]

theorem diagonal (x y : PrimeRatio) :
    commCoeff x.num.val x.den.val y.arg = if x = y then -1 else 0 := by
  have hh := x.lt
  rw [commCoeff, vp_complement, vp_complement, mul_sub, mul_sub,
    cross_zero x.num x.den (by omega), cross_zero x.den x.num x.lt_double, vp_arg, vp_arg]
  by_cases h : x = y
  · subst y
    simp [x.ne,x.ne.symm]
  have h₁ : ¬(x.num = y.num ∧ x.den = y.den) :=
    fun he => h (Subtype.ext (Prod.ext he.1 he.2))
  have h₂ : ¬(x.num = y.den ∧ x.den = y.num) := by
    rintro ⟨h₃,h₄⟩
    rw [h₃,h₄] at hh
    exact y.lt.not_gt hh
  rw [ite_eq_right h]
  split_ifs <;> norm_num <;> tauto

private theorem reciprocal_complement (p s : OddPrime)
    (h : s.val.val < 2 * p.val.val) (hne : p ≠ s) :
    vp p.val (1 - reciprocal s) = 0 := by
  have hs : (s.val.val : ℚ) ≠ 0 := by exact_mod_cast s.val.property.ne_zero
  have hn := Nat.sub_ne_zero_of_lt s.val.property.one_lt
  have he : 1 - reciprocal s = ((s.val.val - 1 : ℕ) : ℚ) * reciprocal s := by
    rw [Nat.cast_sub s.val.property.one_lt.le, Nat.cast_one, sub_mul, one_mul]
    unfold reciprocal
    rw [mul_inv_cancel₀ hs]
  rw [he, vp_mul _ (by exact_mod_cast hn) (reciprocal_pos s).ne',
    vp_even p (oddPrime_sub_one_dvd s) (by omega), vp_reciprocal, ite_eq_right hne, zero_add]

theorem kills_reciprocal (x : PrimeRatio) (s : OddPrime) :
    commCoeff x.num.val x.den.val (reciprocal s) = 0 := by
  rw [commCoeff, vp_reciprocal, vp_reciprocal]
  by_cases h : x.num = s
  · subst s
    have hl := x.lt
    rw [reciprocal_complement _ _ (by omega) x.ne.symm, ite_eq_right x.ne.symm]
    ring
  by_cases k : x.den = s
  · subst s
    rw [reciprocal_complement _ _ x.lt_double x.ne, ite_eq_right x.ne]
    ring
  rw [ite_eq_right h, ite_eq_right k]
  ring

end PrimeRatio
end Li2Project
