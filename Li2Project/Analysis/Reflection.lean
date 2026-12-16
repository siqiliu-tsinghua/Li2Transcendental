module

public import Li2Project.Analysis.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Euler reflection on the plane with both real cuts removed. -/

public noncomputable section

namespace Li2Project
open Complex Set Filter
open scoped Topology

private def reflection (z : ℂ) := li2 z + li2 (1-z) + log z * log (1-z)

private theorem reflection_deriv {z : ℂ} (hz : z ∈ slitPlane) (hw : 1-z ∈ slitPlane) :
    HasDerivAt reflection 0 z := by
  have h0 := slitPlane_ne_zero hz
  have h1 := slitPlane_ne_zero hw
  have h2 : OffCut (1-z) := offCut_iff.mpr (by rwa [sub_sub_cancel])
  have d := hasDerivAt_id' z
  exact (((li2_deriv (offCut_iff.mpr hw) h0).add
    ((li2_deriv h2 h1).comp z (d.const_sub 1))).add
    ((d.clog hz).mul ((d.const_sub 1).clog hw))).congr_deriv (by
      rw [sub_sub_cancel]
      field_simp
      ring)

private theorem reflection_const {z : ℂ} (hz : z ∈ slitPlane) (hw : 1-z ∈ slitPlane) :
    reflection z = reflection (1/2) := by
  let f := AffineMap.const ℝ ℂ (1 : ℂ) - AffineMap.id ℝ ℂ
  let s := slitPlane ∩ f ⁻¹' slitPlane
  have h : StarConvex ℝ (1/2 : ℂ) slitPlane := by
    simpa using starConvex_ofReal_slitPlane (x := 1/2) (by norm_num)
  have e : f (1/2) = 1/2 := by change (1 : ℂ) - 1/2 = 1/2; norm_num
  have h' : StarConvex ℝ (f (1/2)) slitPlane := by rwa [e]
  have hm : (1/2 : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (.inl (by norm_num))
  have hc : IsPreconnected s :=
    ((h.inter (h'.affine_preimage f)).isPathConnected ⟨hm,show f (1/2) ∈ slitPlane by rwa [e]⟩)
      |>.isConnected.isPreconnected
  have ho : IsOpen s := isOpen_slitPlane.inter (isOpen_slitPlane.preimage
    (show Continuous f from continuous_const.sub continuous_id))
  exact ho.is_const_of_deriv_eq_zero hc
    (fun _ hx => (reflection_deriv hx.1 hx.2).differentiableAt.differentiableWithinAt)
    (fun _ hx => (reflection_deriv hx.1 hx.2).deriv)
    ⟨hz,hw⟩ ⟨hm,show f (1/2) ∈ slitPlane by rwa [e]⟩

private theorem log_product_limit :
    Tendsto (fun x : ℝ => log x * log (1 - (x : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun x : ℝ => Real.log (1-x)) (-1) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_sub 1).log (by norm_num)
  have ht : Tendsto (fun x : ℝ => x⁻¹ * Real.log (1-x)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa [smul_eq_mul] using hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  have hm : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hc := (continuous_ofReal.tendsto _).comp (hm.mul ht)
  rw [zero_mul,ofReal_zero] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin,eventually_lt_nhds (show (0 : ℝ) < 1 from zero_lt_one)
    |>.filter_mono nhdsWithin_le_nhds] with x hx hx'
  change 0 < x at hx
  change ((↑(x*Real.log x * (x⁻¹ * Real.log (1-x)))) : ℂ) = _
  rw [mul_mul_mul_comm,mul_inv_cancel₀ hx.ne',one_mul,ofReal_mul,ofReal_log hx.le,
    ofReal_log (sub_nonneg.mpr hx'.le),ofReal_sub,ofReal_one]

theorem li2_reflection {z : ℂ} (hz : z ∈ slitPlane) (hw : 1-z ∈ slitPlane) :
    li2 z + li2 (1-z) + log z * log (1-z) = piC^2/6 := by
  rw [show li2 z + li2 (1-z) + log z * log (1-z) = reflection (1/2) from
    reflection_const hz hw]
  have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hd : Tendsto (fun x : ℝ => 1 - (x : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hc.const_sub (1 : ℂ)
  have hs : Tendsto (fun x : ℝ => reflection x) (𝓝[>] 0) (𝓝 (piC^2/6)) := by
    have hh := (((li2_continuousAt (z := 0) (by simp [OffCut])).tendsto.comp hc).add
      (li2_continuousAt_one.tendsto.comp hd)).add log_product_limit
    simpa only [reflection,Function.comp_apply,li2_zero,li2_one,zero_add,add_zero] using hh
  have ht : Tendsto (fun _ : ℝ => reflection (1/2)) (𝓝[>] 0) (𝓝 (piC^2/6)) := by
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin,eventually_lt_nhds (show (0 : ℝ) < 1 from zero_lt_one)
      |>.filter_mono nhdsWithin_le_nhds] with x hx hx'
    exact reflection_const (mem_slitPlane_iff.mpr (.inl hx))
      (mem_slitPlane_iff.mpr (.inl (by simpa using sub_pos.mpr hx')))
  exact tendsto_nhds_unique tendsto_const_nhds ht

end Li2Project
