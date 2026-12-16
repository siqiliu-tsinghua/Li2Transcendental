module

public import Li2Project.Analysis.Fraction
public import Li2Project.Orbit.PrimeAction

/-! Once π is fixed, the two values at 1/p and 1-1/p determine
the derivative of log p from those of smaller primes. -/

@[expose] public noncomputable section

namespace Li2Project.Height
open OAI.NumberTheory.Transcendence Set

def Covers (N : ℕ) (s : Set ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ N → ∀ a : ℕ, 0 < a → a < p → fracValue a p ∈ s

variable {D : CDer} {s : Set ℂ} {N : ℕ}

theorem derivative_product {a n : ℕ} (ha : 0 < a) (hl : a < n)
    (h : D (fracValue a n) = 0) (h' : D (fracValue (n-a) n) = 0) :
    D (piC ^ 2 / 6) = D ((natLog n - natLog a) * (natLog n - natLog (n-a))) := by
  rw [← fraction_reflection ha hl, map_add, map_add, h, h', zero_add, zero_add]

theorem fixes_sixth_iff : D (piC ^ 2 / 6) = 0 ↔ D piC = 0 := by
  have h6 : D 6 = 0 := by simpa using D.map_natCast 6
  constructor
  · intro h
    have e : D (piC ^ 2) = 0 := by
      rw [← div_mul_cancel₀ (piC^2) (show (6 : ℂ) ≠ 0 by norm_num)]
      exact D.constField.mul_mem h h6
    rw [pow_two, D.leibniz, smul_eq_mul, ← two_mul] at e
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by norm_num))).resolve_left
      piC_ne_zero
  · intro h
    exact D.constField.div_mem (D.constField.pow_mem h 2) h6

theorem fixes_natLog {n : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ≤ n → D (natLog p) = 0) : D (natLog n) = 0 := by
  rw [natLog, log_nat_sum (Finset.Subset.refl _), Complex.ofReal_sum, map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_natCast]
  exact D.constField.mul_mem (D.map_natCast _)
    (h p.val p.property (Nat.le_of_mem_primeFactors (mem_factorSupport.mp hp)))

private theorem log_diff_ne {n : ℕ} (hn : 1 < n) :
    2 * natLog n - natLog (n-1) ≠ 0 := by
  have hh := Real.log_pos (show 1 < (n : ℝ) by exact_mod_cast hn)
  have hl := Real.log_lt_log (x := ((n-1 : ℕ) : ℝ)) (y := n)
    (by exact_mod_cast Nat.sub_pos_of_lt hn) (by exact_mod_cast show n - 1 < n by omega)
  have h : 2 * Real.log n - Real.log ((n-1 : ℕ) : ℝ) ≠ 0 := by linarith
  simpa only [natLog, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.ofReal_ne_zero.mpr h

theorem Covers.fixes_log (hs : Covers N s) (h : ∀ z ∈ s, D z = 0) (hπ : D piC = 0)
    {p : ℕ} (hp : p.Prime) (hle : p ≤ N) : D (natLog p) = 0 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have h1 := hp.one_lt
    have hf := derivative_product zero_lt_one h1 (h _ (hs p hp hle 1 zero_lt_one h1))
      (h _ (hs p hp hle (p-1) (by omega) (by omega)))
    have hk : D (natLog (p-1)) = 0 := by
      apply fixes_natLog
      exact fun r hr hrp => ih r (by omega) hr (by omega)
    rw [fixes_sixth_iff.mpr hπ, natLog_one, sub_zero, D.leibniz, map_sub, hk,
      sub_zero, smul_eq_mul, smul_eq_mul] at hf
    apply (mul_eq_zero.mp (show (2 * natLog p - natLog (p-1)) * D (natLog p) = 0 by
      linear_combination -hf)).resolve_left (log_diff_ne h1)

theorem fixes_pi_of_thirds_quarters (h : ∀ z ∈ s, D z = 0)
    (h13 : fracValue 1 3 ∈ s) (h23 : fracValue 2 3 ∈ s)
    (h14 : fracValue 1 4 ∈ s) (h34 : fracValue 3 4 ∈ s) : D piC = 0 := by
  have e := congrArg D thirds_quarters
  rw [map_add, D.leibniz, map_sub, map_sub, h _ h13, h _ h23, h _ h14, h _ h34,
    deriv_two, map_neg] at e
  apply fixes_sixth_iff.mp
  simpa using e.symm

end Li2Project.Height
