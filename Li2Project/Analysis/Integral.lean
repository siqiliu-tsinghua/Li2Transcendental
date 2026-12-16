module

public import Li2Project.Analysis.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.ProjIcc

/-! Regularity on the closed unit square and evaluation of the inner integral. -/

public noncomputable section

namespace Li2Project
open Set MeasureTheory
open scoped Interval

variable {z : ℂ} {s t : ℝ}

theorem offCut_iff : OffCut z ↔ 1 - z ∈ Complex.slitPlane := by
  simp [OffCut, Complex.mem_slitPlane_iff, sub_pos, or_iff_not_imp_right]

theorem isOpen_offCut : IsOpen {z | OffCut z} := by
  simp_rw [offCut_iff]
  exact Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)

theorem OffCut.ne_one (h : OffCut z) : z ≠ 1 :=
  Ne.symm (sub_ne_zero.mp (Complex.slitPlane_ne_zero (offCut_iff.mp h)))

theorem OffCut.scale (h : OffCut z) (hs : s ∈ Icc (0 : ℝ) 1) : OffCut (s * z) := by
  intro him
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero] at him ⊢
  rcases mul_eq_zero.mp him with h0 | h0
  · simp [h0]
  have h' := h h0
  by_cases hz : 0 ≤ z.re
  · exact lt_of_le_of_lt (mul_le_of_le_one_left hz hs.2) h'
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hs.1 (le_of_not_ge hz)) zero_lt_one

theorem unit_mul_mem (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    s * t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_right hs.1 ht.2).trans hs.2⟩

theorem denom_slit (hz : OffCut z) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    1 - (s : ℂ) * t * z ∈ Complex.slitPlane := by
  rw [← Complex.ofReal_mul]
  exact offCut_iff.mp (hz.scale (unit_mul_mem hs ht))

theorem denom_ne_zero (hz : OffCut z) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    1 - (s : ℂ) * t * z ≠ 0 :=
  Complex.slitPlane_ne_zero (denom_slit hz hs ht)

theorem continuousOn_kernel (hz : OffCut z) (hs : s ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (kernel z s) (Icc 0 1) := by
  unfold kernel
  exact continuousOn_const.div (by fun_prop) (fun _ ht => denom_ne_zero hz hs ht)

theorem integrable_kernel (hz : OffCut z) (hs : s ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (kernel z s) volume 0 1 :=
  (continuousOn_kernel hz hs).intervalIntegrable_of_Icc zero_le_one

theorem continuousOn_inner (hz : OffCut z) : ContinuousOn (inner z) (Icc 0 1) := by
  let clip := projIcc (0 : ℝ) 1 zero_le_one
  let f := fun s t : ℝ => kernel z (clip s) (clip t)
  have hf : Continuous (Function.uncurry f) := by
    have hc : Continuous (fun x => (clip x : ℝ)) := continuous_projIcc.subtype_val
    exact continuous_const.div (by fun_prop) fun x =>
      denom_ne_zero hz (clip x.1).property (clip x.2).property
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf 0 1).continuousOn.congr ?_
  intro s hs
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  simp [f, clip, projIcc_of_mem _ hs, projIcc_of_mem _ ht]

theorem integrable_core (hz : OffCut z) : IntervalIntegrable (inner z) volume 0 1 :=
  (continuousOn_inner hz).intervalIntegrable_of_Icc zero_le_one

/-- This identity also holds at s = 0 without division. -/
theorem mul_inner (hz : OffCut z) (hs : s ∈ Icc (0 : ℝ) 1) :
    (s : ℂ) * inner z s = -Complex.log (1 - s * z) := by
  let F := fun t : ℝ => -Complex.log (1 - (s : ℂ) * t * z)
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt F ((s : ℂ) * kernel z s t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hd' := (((((hasDerivAt_id' t).ofReal_comp.const_mul (s : ℂ)).mul_const z).const_sub
      1).clog_real (denom_slit hz hs ht)).neg
    simpa [F, kernel, neg_div, mul_div_assoc] using! hd'
  rw [inner, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((integrable_kernel hz hs).const_mul _)]
  simp [F]

theorem inner_eq_log (hz : OffCut z) (hs : s ∈ Ioc (0 : ℝ) 1) :
    inner z s = -Complex.log (1 - s * z) / s := by
  rw [eq_div_iff (by exact_mod_cast hs.1.ne'), mul_comm]
  exact mul_inner hz (Ioc_subset_Icc_self hs)

theorem inv_offCut {x : ℝ} (hx : 1 < x) : OffCut (x : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv]
  exact fun _ => inv_lt_one_of_one_lt₀ hx

end Li2Project
