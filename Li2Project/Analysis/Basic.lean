module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Numerical definition. The value on the cut is the limit from below. -/

@[expose] public noncomputable section

namespace Li2Project

def piC : ℂ := (Real.pi : ℂ)

def OffCut (z : ℂ) : Prop := z.im = 0 → z.re < 1

def kernel (z : ℂ) (s t : ℝ) : ℂ := z / (1 - (s : ℂ) * t * z)

def inner (z : ℂ) (s : ℝ) : ℂ := ∫ t in (0 : ℝ)..1, kernel z s t

def core (z : ℂ) : ℂ := ∫ s in (0 : ℝ)..1, inner z s

def li2 (z : ℂ) : ℂ :=
  if z = 1 then piC ^ 2 / 6
  else if z.im = 0 ∧ 1 < z.re then
    piC ^ 2 / 3 - (Real.log z.re : ℂ) ^ 2 / 2 - core z⁻¹ -
      Complex.I * piC * Real.log z.re
  else core z

def upper (z : ℂ) : ℂ := star (li2 (star z))

theorem li2_eq_core {z : ℂ} (hz : OffCut z) : li2 z = core z := by
  have h : z ≠ 1 := by
    rintro rfl
    exact lt_irrefl _ (show (1 : ℝ) < 1 from hz rfl)
  exact (ite_eq_right h).trans (ite_eq_right fun hc => (hz hc.1).asymm hc.2)

@[simp] theorem li2_zero : li2 0 = 0 := by
  rw [li2_eq_core (by intro _; exact zero_lt_one)]
  simp [core, inner, kernel]

@[simp] theorem li2_one : li2 1 = piC ^ 2 / 6 := ite_eq_left rfl

theorem li2_on_cut {x : ℝ} (hx : 1 < x) :
    li2 x = piC ^ 2 / 3 - (Real.log x : ℂ) ^ 2 / 2 - core (x : ℂ)⁻¹ -
      Complex.I * piC * Real.log x := by
  rw [li2, ite_eq_right (by exact_mod_cast hx.ne'), ite_eq_left ⟨rfl, hx⟩]
  rfl

@[simp] theorem upper_zero : upper 0 = 0 := by simp [upper]

/-- The principal logarithm of a negative real has imaginary part π.
Thus this is the continuation from below when z is on the cut. -/
def logB (z : ℂ) : ℂ := -Complex.log (1 - z)

theorem logB_ne_zero {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : logB z ≠ 0 := by
  intro h
  have h' := Complex.exp_log (sub_ne_zero.mpr h1.symm)
  rw [neg_eq_zero.mp h, Complex.exp_zero] at h'
  exact h0 (sub_eq_self.mp h'.symm)

end Li2Project
