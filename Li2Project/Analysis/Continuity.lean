module

public import Li2Project.Analysis.Branch

/-! Continuity at the branch point, including approaches from outside the disk. -/

public noncomputable section

namespace Li2Project
open Complex Set Filter
open scoped Topology

theorem li2_continuousOn_disk : ContinuousOn li2 {z : ℂ | ‖z‖ ≤ 1} := by
  let f (n : ℕ) (z : ℂ) := z ^ n / (n : ℂ) ^ 2
  have hc : ∀ n, ContinuousOn (f n) {z : ℂ | ‖z‖ ≤ 1} :=
    fun n => (show Continuous (f n) by unfold f; fun_prop).continuousOn
  have hm (n : ℕ) (z : ℂ) (hz : z ∈ {w : ℂ | ‖w‖ ≤ 1}) :
      ‖f n z‖ ≤ 1 / (n : ℝ)^2 := by
    simp only [f,norm_div,norm_pow,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hz) (sq_nonneg _)
  apply (continuousOn_tsum hc hasSum_zeta_two.summable hm).congr
  exact fun _ hz => (li2_hasSum_zeroBased hz).tsum_eq.symm

private theorem li2_ext_continuous (s : Set ℂ)
    (hs : ∀ z ∈ s, 1 < ‖z‖) (c : ℂ) (hc : c^2 = -piC^2)
    (h : ∀ z ∈ s, 0 < z.re →
      li2 z = -(piC ^ 2 / 6) - (log z + c) ^ 2 / 2 - li2 z⁻¹) :
    ContinuousWithinAt li2 s 1 := by
  have hi : ContinuousWithinAt (fun z : ℂ => li2 z⁻¹) s 1 := by
    apply (li2_continuousOn_disk (1 : ℂ)⁻¹ (by simp)).comp
      (f := fun z : ℂ => z⁻¹) (continuousAt_id.inv₀ one_ne_zero).continuousWithinAt
    intro z hz
    change ‖z⁻¹‖ ≤ 1
    rw [norm_inv]
    exact (inv_lt_one_of_one_lt₀ (hs z hz)).le
  have hl : ContinuousAt log 1 := continuousAt_clog one_mem_slitPlane
  have he : -(piC ^ 2 / 6) - (log 1 + c) ^ 2 / 2 - li2 (1 : ℂ)⁻¹ = li2 1 := by
    rw [log_one,zero_add,hc,inv_one,li2_one]
    ring
  have ht := ((tendsto_const_nhds (x := -(piC^2/6))).sub
    (((hl.continuousWithinAt (s := s)).tendsto.add_const c).pow 2 |>.div_const 2)).sub hi.tendsto
  change Tendsto li2 _ _
  rw [← he]
  refine ht.congr' ?_
  have hr : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), 0 < z.re :=
    continuous_re.continuousAt.eventually (lt_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin,hr.filter_mono nhdsWithin_le_nhds] with z hz hpos
  exact (h z hz hpos).symm

theorem li2_continuousAt_one : ContinuousAt li2 1 := by
  let d := {z : ℂ | ‖z‖ ≤ 1}
  let a := {z : ℂ | 1 < ‖z‖ ∧ z.im ≤ 0}
  let b := {z : ℂ | 1 < ‖z‖ ∧ 0 < z.im}
  have ha : ContinuousWithinAt li2 a 1 := by
    refine li2_ext_continuous a (fun _ hz => hz.1) (piC*I) (by rw [mul_pow,I_sq,mul_neg_one]) ?_
    intro z hz hp
    rcases lt_or_eq_of_le hz.2 with him|him
    · exact li2_lower_inversion him
    have he : (z.re : ℂ) = z := Complex.ext rfl him.symm
    have hgt := hz.1
    rw [← he,norm_real,Real.norm_eq_abs,abs_of_pos hp] at hgt
    simpa only [he] using li2_cut_inversion hgt
  have hb : ContinuousWithinAt li2 b 1 := by
    refine li2_ext_continuous b (fun _ hz => hz.1) (-(piC*I))
      (by rw [neg_sq,mul_pow,I_sq,mul_neg_one]) ?_
    intro z hz _
    simpa only [sub_eq_add_neg] using li2_upper_inversion hz.2
  have hu : d ∪ (a ∪ b) = univ := by
    apply eq_univ_of_forall
    intro z
    rcases le_or_gt ‖z‖ 1 with hv|hv
    · exact .inl hv
    exact .inr ((le_or_gt z.im 0).imp (And.intro hv) (And.intro hv))
  rw [← continuousWithinAt_univ,← hu]
  exact (li2_continuousOn_disk 1 (by simp)).union (ha.union hb)

end Li2Project
