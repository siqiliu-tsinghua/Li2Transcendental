module

public import Li2Project.Analysis.Nonzero
public import Li2Project.Analysis.Remainder

/-! Closed-disk expansion by integrating a finite geometric sum.
The term at index zero is zero by total division. -/

public noncomputable section

namespace Li2Project

variable {z : ℂ}

theorem offCut_of_norm_le_one (h : ‖z‖ ≤ 1) (hne : z ≠ 1) : OffCut z := by
  intro hi
  exact lt_of_le_of_ne ((Complex.re_le_norm z).trans h) (fun e => hne (Complex.ext e hi))

theorem li2_hasSum_zeroBased (h : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ => z ^ n / (n : ℂ) ^ 2) (li2 z) := by
  by_cases h1 : z = 1
  · subst z
    simpa [piC] using Complex.hasSum_ofReal.mpr hasSum_zeta_two
  apply (hasSum_nat_add_iff' 1).mp
  simpa using li2_hasSum_integral (offCut_of_norm_le_one h h1) h

theorem li2_hasSum (h : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ => z ^ (n + 1) / ((n : ℂ) + 1) ^ 2) (li2 z) := by
  simpa using (hasSum_nat_add_iff' 1).mpr (li2_hasSum_zeroBased h)

theorem li2_double (h : ‖z‖ ≤ 1) :
    li2 z + li2 (-z) = li2 (z ^ 2) / 2 := by
  have hz : ‖z ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) h
  have hs := (li2_hasSum_zeroBased h).add
    (li2_hasSum_zeroBased (z := -z) (by simpa))
  apply hs.unique
  rw [← add_zero (li2 (z ^ 2) / 2)]
  apply HasSum.even_add_odd
  · convert (li2_hasSum_zeroBased hz).div_const (2 : ℂ) using 1
    funext n
    simp only [pow_mul, neg_sq, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    ring
  · convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0) using 1
    funext n
    simp [pow_succ, pow_mul, neg_div]

@[simp] theorem li2_neg_one : li2 (-1) = -(piC ^ 2 / 12) := by
  have h := li2_double (z := 1) (by simp)
  rw [one_pow, li2_one] at h
  linear_combination h

end Li2Project
