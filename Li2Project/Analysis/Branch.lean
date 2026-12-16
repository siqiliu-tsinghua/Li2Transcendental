module

public import Li2Project.Analysis.Derivative
public import Li2Project.Analysis.Series
public import Mathlib.Analysis.Complex.Convex

/-!
The inversion identity is constant on the plane slit along the nonnegative ray.
We first prove the compatible logarithm identity on that same domain. Taking
limits there identifies the values on the two lips of the original cut.
-/

public noncomputable section

namespace Li2Project
open Complex Set Filter
open scoped Topology ComplexConjugate

variable {z : ℂ}

private theorem const_neg_slit {f : ℂ → ℂ}
    (hd : ∀ w : ℂ, -w ∈ slitPlane → HasDerivAt f 0 w)
    (hz : -z ∈ slitPlane) : f z = f (-1) := by
  let S := {w : ℂ | -w ∈ slitPlane}
  have hopen : IsOpen S := isOpen_slitPlane.preimage continuous_neg
  have hconn : IsPreconnected S := by
    have h : S = (fun w : ℂ => -w) '' slitPlane := by
      ext w
      exact ⟨fun hw => ⟨-w, hw, neg_neg _⟩, by rintro ⟨x, hx, rfl⟩; simpa [S]⟩
    rw [h]
    exact (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected.image
      _ continuous_neg.continuousOn
  exact hopen.is_const_of_deriv_eq_zero hconn
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz (by simp [S])

private theorem neg_slit_props (hz : -z ∈ slitPlane) :
    z ≠ 0 ∧ OffCut z ∧ OffCut z⁻¹ := by
  have h0 := neg_ne_zero.mp (slitPlane_ne_zero hz)
  have hr : z.im = 0 → z.re < 0 := by
    simpa [mem_slitPlane_iff, or_iff_not_imp_right] using hz
  refine ⟨h0, fun h => (hr h).trans zero_lt_one, fun h => ?_⟩
  rw [inv_im, div_eq_zero_iff] at h
  rw [inv_re]
  exact (div_neg_of_neg_of_pos (hr (neg_eq_zero.mp (h.resolve_right
    (normSq_pos.mpr h0).ne'))) (normSq_pos.mpr h0)).trans zero_lt_one

theorem log_sub_inv (hz : -z ∈ slitPlane) :
    log (1 - z) = log (-z) + log (1 - z⁻¹) := by
  let F := fun x : ℂ => log (1 - x) - log (-x) - log (1 - x⁻¹)
  have hd (x : ℂ) (hx : -x ∈ slitPlane) : HasDerivAt F 0 x := by
    obtain ⟨h0, h1, h2⟩ := neg_slit_props hx
    have hm : 1 - x ≠ 0 := slitPlane_ne_zero (offCut_iff.mp h1)
    have d := hasDerivAt_id' x
    refine ((((d.const_sub 1).clog (offCut_iff.mp h1)).sub (d.neg.clog hx)).sub
      (((d.inv h0).const_sub 1).clog (offCut_iff.mp h2))).congr_deriv ?_
    simp only [Pi.inv_apply, Pi.neg_apply]
    rw [show 1 - x⁻¹ = -(1 - x) / x by field_simp; ring]
    field_simp
    ring
  have h := const_neg_slit hd hz
  simp only [F, inv_neg, inv_one, neg_neg, log_one, sub_zero, sub_self] at h
  linear_combination h

theorem li2_inversion (hz : -z ∈ slitPlane) :
    li2 z + li2 z⁻¹ + log (-z) ^ 2 / 2 = -(piC ^ 2 / 6) := by
  let F := fun x : ℂ => li2 x + li2 x⁻¹ + log (-x) ^ 2 / 2
  have hd (x : ℂ) (hx : -x ∈ slitPlane) : HasDerivAt F 0 x := by
    obtain ⟨h0, h1, h2⟩ := neg_slit_props hx
    have d := hasDerivAt_id' x
    refine (((li2_deriv h1 h0).add ((li2_deriv h2 (inv_ne_zero h0)).comp x (d.inv h0))).add
      (((d.neg.clog hx).pow 2).div_const 2)).congr_deriv ?_
    rw [log_sub_inv hx]
    norm_num
    field_simp
    ring
  rw [show li2 z + li2 z⁻¹ + log (-z) ^ 2 / 2 = F (-1) from const_neg_slit hd hz]
  simp [F]
  ring

theorem log_neg_of_im_neg (hz : z.im < 0) : log (-z) = log z + piC * I := by
  apply Complex.ext <;> simp [piC, log_re, log_im, arg_neg_eq_arg_add_pi_of_im_neg hz]

theorem log_neg_of_im_pos (hz : 0 < z.im) : log (-z) = log z - piC * I := by
  apply Complex.ext <;> simp [piC, log_re, log_im, arg_neg_eq_arg_sub_pi_of_im_pos hz]

/-- On the lower half-plane the continuation has the positive sign in log(-z). -/
theorem li2_lower_inversion (hz : z.im < 0) :
    li2 z = -(piC ^ 2 / 6) - (log z + piC * I) ^ 2 / 2 - li2 z⁻¹ := by
  have h := li2_inversion (z := z) (mem_slitPlane_iff.mpr (Or.inr (by simpa using hz.ne)))
  rw [log_neg_of_im_neg hz] at h
  linear_combination h

theorem li2_upper_inversion (hz : 0 < z.im) :
    li2 z = -(piC ^ 2 / 6) - (log z - piC * I) ^ 2 / 2 - li2 z⁻¹ := by
  have h := li2_inversion (z := z) (mem_slitPlane_iff.mpr (Or.inr (by simpa using hz.ne')))
  rw [log_neg_of_im_pos hz] at h
  linear_combination h

theorem li2_cut_inversion {x : ℝ} (hx : 1 < x) :
    li2 x = -(piC ^ 2 / 6) - (log x + piC * I) ^ 2 / 2 - li2 (x : ℂ)⁻¹ := by
  rw [li2_on_cut hx, li2_eq_core (inv_offCut hx), ← ofReal_log (zero_le_one.trans hx.le)]
  linear_combination (piC ^ 2 / 2) * I_sq

theorem li2_lower_limit {x : ℝ} (hx : 1 < x) :
    Tendsto li2 (𝓝[{w : ℂ | w.im < 0}] (x : ℂ)) (𝓝 (li2 x)) := by
  have hx0 := zero_lt_one.trans hx
  have hl : ContinuousAt log (x : ℂ) := continuousAt_clog (mem_slitPlane_iff.mpr (Or.inl hx0))
  have hi : ContinuousAt (fun w : ℂ => li2 w⁻¹) (x : ℂ) :=
    (li2_continuousAt (inv_offCut hx)).comp
      (f := fun w : ℂ => w⁻¹) (continuousAt_id.inv₀ (ofReal_ne_zero.mpr hx0.ne'))
  rw [li2_cut_inversion hx]
  refine ((tendsto_const_nhds.sub (((hl.tendsto.add_const (piC * I)).pow 2).div_const 2)).sub
    hi.tendsto |>.mono_left nhdsWithin_le_nhds).congr' ?_
  exact mem_of_superset self_mem_nhdsWithin fun _ hw => (li2_lower_inversion hw).symm

theorem li2_upper_limit {x : ℝ} (hx : 1 < x) :
    Tendsto li2 (𝓝[{w : ℂ | 0 < w.im}] (x : ℂ)) (𝓝 (upper x)) := by
  have hc : Tendsto conj (𝓝[{w : ℂ | 0 < w.im}] (x : ℂ))
      (𝓝[{w : ℂ | w.im < 0}] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_conj.tendsto (x : ℂ)).mono_left
        (nhdsWithin_le_nhds (s := {w : ℂ | 0 < w.im}))
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact show (conj w).im < 0 by simpa using (show 0 < w.im from hw)
  change Tendsto li2 _ (𝓝 (conj (li2 (conj (x : ℂ)))))
  rw [conj_ofReal]
  refine ((continuous_conj.tendsto _).comp ((li2_lower_limit hx).comp hc)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hoff : OffCut w := fun h => False.elim ((show 0 < w.im from hw).ne' h)
  exact upper_off_cut hoff

end Li2Project
