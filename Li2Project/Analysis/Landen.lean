module

public import Li2Project.Analysis.Derivative

/-! Landen's involution on the complex plane slit along [1,∞). -/

public noncomputable section

namespace Li2Project
open Complex Set

variable {z : ℂ}

private theorem one_sub_landen (hz : OffCut z) :
    1 - z / (z-1) = (1-z)⁻¹ := by
  have h : z-1 ≠ 0 := sub_ne_zero.mpr hz.ne_one
  have h' : 1-z ≠ 0 := sub_ne_zero.mpr hz.ne_one.symm
  field_simp
  ring

theorem OffCut.landen (hz : OffCut z) : OffCut (z / (z-1)) := by
  rw [offCut_iff, one_sub_landen hz, mem_slitPlane_iff, inv_re, inv_im]
  have hn := normSq_pos.mpr (slitPlane_ne_zero (offCut_iff.mp hz))
  rcases mem_slitPlane_iff.mp (offCut_iff.mp hz) with h | h
  · exact .inl (div_pos h hn)
  · right
    exact div_ne_zero (neg_ne_zero.mpr h) hn.ne'

private def landenSum (z : ℂ) := li2 z + li2 (z / (z-1)) + log (1-z)^2/2

private theorem landen_deriv (hz : OffCut z) : HasDerivAt landenSum 0 z := by
  have d := hasDerivAt_id' z
  have h := sub_ne_zero.mpr hz.ne_one
  have g := d.div (d.sub_const 1) h
  have a := (((d.const_sub 1).clog (offCut_iff.mp hz)).pow 2).div_const 2
  by_cases he : z = 0
  · subst z
    have w : HasDerivAt li2 1 ((0 : ℂ) / (0-1)) := by simpa using li2_deriv_zero
    exact ((li2_deriv_zero.add (w.comp (h := fun y => y / (y-1)) 0 g)).add a).congr_deriv (by norm_num)
  have h' : 1-z ≠ 0 := sub_ne_zero.mpr hz.ne_one.symm
  refine (((li2_deriv hz he).add
    ((li2_deriv hz.landen (div_ne_zero he h)).comp (h := fun y => y / (y-1)) z g)).add a).congr_deriv ?_
  rw [one_sub_landen hz, log_inv _ (slitPlane_arg_ne_pi (offCut_iff.mp hz))]
  field_simp
  ring

theorem li2_landen (hz : OffCut z) :
    li2 z + li2 (z / (z-1)) = -(log (1-z)^2/2) := by
  have hs : StarConvex ℝ (0 : ℂ) {w | OffCut w} := by
    intro w hw a b ha hb hab
    rw [smul_zero, zero_add, real_smul]
    exact OffCut.scale hw ⟨hb, by linarith⟩
  have h0 : OffCut 0 := by simp [OffCut]
  have h := isOpen_offCut.is_const_of_deriv_eq_zero
    (hs.isPathConnected h0).isConnected.isPreconnected
    (fun _ hw => (landen_deriv hw).differentiableAt.differentiableWithinAt)
    (fun _ hw => (landen_deriv hw).deriv) hz h0
  apply eq_neg_of_add_eq_zero_left
  simpa [landenSum] using h

end Li2Project
