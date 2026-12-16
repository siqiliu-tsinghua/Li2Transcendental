module

public import Li2Project.Analysis.LogValuation
public import Li2Project.Algebra.MoveOne
public import Li2Project.Arithmetic.OddPrime
public import Mathlib.RingTheory.Derivation.Lie
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod

/-! Infinitesimal prime translations and their commutators. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence

theorem deriv_I (D : CDer) : D Complex.I = 0 :=
  D.eq_zero_qbar (Complex.isIntegral_I ℚ)

theorem deriv_two (D : CDer) : D 2 = 0 := by
  simpa using D.map_natCast 2

theorem deriv_int_mul (D : CDer) (a : ℤ) (x : ℂ) :
    D (a * x) = a * D x := by
  rw [D.leibniz, D.map_intCast, smul_zero, add_zero, smul_eq_mul]

theorem Period.deriv_tate {D : CDer} (hπ : D piC = 0) : D tatePeriod = 0 := by
  change D (2 * piC * Complex.I) = 0
  simp [D.leibniz, deriv_two, hπ, deriv_I]

/-- Two logarithms of the same number differ by an integer Tate period. -/
theorem deriv_eq_of_exp_eq {D : CDer} (hπ : D piC = 0)
    {x y : ℂ} (h : Complex.exp x = Complex.exp y) : D x = D y := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  change x = y + n * tatePeriod at hn
  rw [hn, map_add, deriv_int_mul, Period.deriv_tate hπ, mul_zero, add_zero]

/-- Values on all logarithms are specified for one and the same field derivation. -/
def PrimeDirection (p : Nat.Primes) (D : CDer) : Prop :=
  D piC = 0 ∧ ∀ r : Nat.Primes, D (base (some r)) = if p = r then 1 else 0

variable {p r : Nat.Primes} {D E : CDer}

theorem exists_primeDirection (hb : AlgebraicIndependent qbar base) (p : Nat.Primes) :
    ∃ D, PrimeDirection p D := by
  let v : Option Nat.Primes → ℂ := fun i => i.elim 0 (fun r => if p = r then 1 else 0)
  obtain ⟨D, h⟩ := FieldDerivation.derivation_of_independent
    (hb.restrictScalars (algebraMap ℚ qbar).injective) v
  exact ⟨D, h none, fun r => h (some r)⟩

theorem PrimeDirection.log_rat (hd : PrimeDirection p D) {q : ℚ} (hq : q ≠ 0) :
    D (Complex.log (q : ℂ)) = vp p q := by
  rw [complex_log_rat_sum hq (Finset.subset_insert p _), map_add, map_sum]
  have hc : D (if q < 0 then piC * Complex.I else 0) = 0 := by
    split <;> simp [D.leibniz, hd.1, deriv_I]
  rw [hc, add_zero, Finset.sum_eq_single_of_mem p (Finset.mem_insert_self _ _)]
  · rw [deriv_int_mul, hd.2, ite_eq_left rfl, mul_one]
  · intro j _ hj
    rw [deriv_int_mul, hd.2, ite_eq_right (Ne.symm hj), mul_zero]

theorem PrimeDirection.log_complement (hd : PrimeDirection p D) {q : ℚ} (h1 : q ≠ 1) :
    D (logB q) = -(vp p (1 - q) : ℂ) := by
  rw [logB, map_neg]
  simpa using congrArg Neg.neg (hd.log_rat (sub_ne_zero.mpr h1.symm))

def PrimeAction (p : Nat.Primes) (D : CDer) : Prop :=
  PrimeDirection p D ∧ ∀ q : ℚ, q ≠ 0 → q ≠ 1 → D (li2 q) = vp p q * logB q

theorem PrimeDirection.commutator_base (hr : PrimeDirection r D) (hp : PrimeDirection p E)
    (i : Option Nat.Primes) : ⁅D, E⁆ (base i) = 0 := by
  rw [Derivation.commutator_apply]
  cases i with
  | none => change D (E piC) - E (D piC) = 0; simp [hr.1, hp.1]
  | some s =>
    rw [hr.2, hp.2]
    split_ifs <;> simp

theorem PrimeAction.commutator (hr : PrimeAction r D) (hp : PrimeAction p E)
    {q : ℚ} (h0 : q ≠ 0) (h1 : q ≠ 1) :
    ⁅D, E⁆ (li2 q) = (commCoeff r p q : ℂ) := by
  rw [Derivation.commutator_apply, hp.2 q h0 h1, hr.2 q h0 h1,
    deriv_int_mul, deriv_int_mul, hr.1.log_complement h1, hp.1.log_complement h1, commCoeff]
  push_cast
  ring

end Li2Project
