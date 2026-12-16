module

public import Li2Project.Analysis.Reflection

/-! Checks of the logarithmic square term and both signs on the cut at 2. -/

public noncomputable section

namespace Li2Project
open Complex

theorem li2_half : li2 (1/2) = piC^2/12 - (Real.log 2 : ℂ)^2/2 := by
  have he : (1 : ℂ) - 1/2 = 1/2 := by norm_num
  have hh : (1/2 : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (.inl (by norm_num))
  have hl : log (1/2) = -(Real.log 2 : ℂ) := by
    rw [show (1/2 : ℂ) = ((↑((2 : ℝ)⁻¹)) : ℂ) by push_cast; ring,
      ← ofReal_log (by positivity),Real.log_inv,ofReal_neg]
  have h := li2_reflection hh (by rwa [he])
  rw [he,hl] at h
  linear_combination h/2

theorem li2_two : li2 2 = piC^2/4 - I*piC*Real.log 2 := by
  have h := li2_on_cut (x := 2) (by norm_num)
  rw [← li2_eq_core (inv_offCut (by norm_num)),ofReal_ofNat,← one_div,li2_half] at h
  rw [h]
  ring

theorem upper_two : upper 2 = piC^2/4 + I*piC*Real.log 2 := by
  have h := jump_on_cut (x := 2) (by norm_num)
  rw [ofReal_ofNat, li2_two] at h
  linear_combination h

end Li2Project
