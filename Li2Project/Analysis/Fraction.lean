module

public import Li2Project.Analysis.Reflection
public import Li2Project.Analysis.Landen
public import Li2Project.Analysis.Series

/-! Euler reflection at a proper fraction. The values at thirds and
quarters already recover π² by a rational linear combination. -/

@[expose] public noncomputable section

namespace Li2Project.Height
open Complex

def fracValue (a n : ℕ) : ℂ := li2 ((a : ℂ) / n)
def natLog (n : ℕ) : ℂ := Real.log (n : ℝ)

@[simp] theorem natLog_one : natLog 1 = 0 := by simp [natLog]

theorem natLog_four : natLog 4 = 2 * natLog 2 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, natLog, Nat.cast_mul,
    Real.log_mul (by norm_num) (by norm_num), Complex.ofReal_add, ← two_mul]
  rfl

private theorem log_fraction {a n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    log ((a : ℂ) / n) = natLog a - natLog n := by
  have h : 0 < (a : ℝ) / n := by positivity
  rw [← ofReal_natCast, ← ofReal_natCast n, ← ofReal_div, ← ofReal_log h.le,
    Real.log_div (by positivity) (by positivity), ofReal_sub]
  rfl

private theorem slit_fraction {a n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    (a : ℂ) / n ∈ slitPlane := by
  rw [← ofReal_natCast, ← ofReal_natCast n, ← ofReal_div]
  exact mem_slitPlane_iff.mpr (.inl (by rw [ofReal_re]; positivity))

theorem fraction_reflection {a n : ℕ} (ha : 0 < a) (hl : a < n) :
    fracValue a n + fracValue (n-a) n + (natLog n - natLog a) * (natLog n - natLog (n-a)) =
      piC ^ 2 / 6 := by
  have hn := ha.trans hl
  have hb := Nat.sub_pos_of_lt hl
  have hc : 1 - (a : ℂ) / n = ((n-a : ℕ) : ℂ) / n := by
    rw [Nat.cast_sub hl.le, sub_div, div_self (show (n : ℂ) ≠ 0 by exact_mod_cast hn.ne')]
  have e := li2_reflection (slit_fraction ha hn) (by rw [hc]; exact slit_fraction hb hn)
  rw [hc, log_fraction ha hn, log_fraction hb hn] at e
  unfold fracValue
  linear_combination e

private theorem landen_half :
    li2 (-(1/2 : ℂ)) + fracValue 1 3 = -((natLog 3 - natLog 2)^2 / 2) := by
  have h := li2_landen (z := -(1/2)) (by intro _; norm_num)
  rw [show -(1/2 : ℂ) / (-(1/2)-1) = (1:ℕ)/(3:ℂ) by norm_num,
    show 1 - -(1/2 : ℂ) = ((3:ℕ) : ℂ) / ((2:ℕ) : ℂ) by norm_num,
    log_fraction (by decide) (by decide)] at h
  simpa only [fracValue, Nat.cast_ofNat] using h

private theorem double_half :
    fracValue 1 2 + li2 (-(1/2 : ℂ)) = fracValue 1 4 / 2 := by
  have h := li2_double (z := 1/2) (by norm_num)
  rw [show (1/2 : ℂ)^2 = 1/4 by norm_num] at h
  simpa only [fracValue, Nat.cast_ofNat, Nat.cast_one] using h

theorem thirds_quarters :
    2 * (fracValue 1 3 - fracValue 2 3) + (fracValue 1 4 - fracValue 3 4) =
      -(piC ^ 2 / 6) := by
  have e2 := fraction_reflection (a := 1) (n := 2) (by decide) (by decide)
  have e3 := fraction_reflection (a := 1) (n := 3) (by decide) (by decide)
  have e4 := fraction_reflection (a := 1) (n := 4) (by decide) (by decide)
  norm_num only [Nat.reduceSub, natLog_one, natLog_four] at e2 e3 e4
  linear_combination 2 * e2 - 2 * e3 - e4 - 4 * double_half + 4 * landen_half

end Li2Project.Height
