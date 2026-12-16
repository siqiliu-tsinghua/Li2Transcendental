module

public import Li2Project.Analysis.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Differentiate under the outer integral on a compact neighborhood of each off-cut point. -/

public noncomputable section

namespace Li2Project
open Set MeasureTheory Filter Metric
open scoped Topology Interval

variable {z : ℂ} {s : ℝ}

theorem inner_deriv (hz : OffCut z) (hs : s ∈ Ioc (0 : ℝ) 1) :
    HasDerivAt (fun w : ℂ => inner w s) (1 / (1 - s * z)) z := by
  have hd := ((((hasDerivAt_id' z).const_mul (s : ℂ)).const_sub 1).clog
    (offCut_iff.mp (hz.scale (Ioc_subset_Icc_self hs)))).neg.div_const (s : ℂ)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_offCut.mem_nhds hz] with w hw
    exact inner_eq_log hw hs
  · have h0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.1.ne'
    field_simp

theorem denom_linear_ne_zero (hz : OffCut z) (hs : s ∈ Icc (0 : ℝ) 1) :
    1 - s * z ≠ 0 :=
  Complex.slitPlane_ne_zero (offCut_iff.mp (hz.scale hs))

theorem li2_deriv_integral (hz : OffCut z) :
    HasDerivAt li2 (∫ s in (0 : ℝ)..1, (1 : ℂ) / (1 - s * z)) z := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_offCut.mem_nhds hz)
  let g := fun (w : ℂ) (s : ℝ) => (1 : ℂ) / (1 - s * w)
  have hc : ContinuousOn (Function.uncurry g) (closedBall z r ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.div (by fun_prop) (fun p hp => denom_linear_ne_zero (hball hp.1) hp.2)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z r).prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hc' : ContinuousOn (g z) (Icc 0 1) :=
    continuousOn_const.div (by fun_prop) (fun _ hs => denom_linear_ne_zero hz hs)
  have hd : HasDerivAt core (∫ s in (0 : ℝ)..1, g z s) z := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := inner) (F' := g) (bound := fun _ => C) (closedBall_mem_nhds z hr)
      ?_ (integrable_core hz) ?_ ?_ intervalIntegrable_const ?_).2
    · filter_upwards [isOpen_offCut.mem_nhds hz] with w hw
      rw [uIoc_of_le zero_le_one]
      exact (integrable_core hw).aestronglyMeasurable
    · rw [uIoc_of_le zero_le_one]
      exact (hc'.intervalIntegrable_of_Icc zero_le_one).aestronglyMeasurable
    · rw [uIoc_of_le zero_le_one]
      exact Eventually.of_forall fun t ht w hw => hC (w, t) ⟨hw, Ioc_subset_Icc_self ht⟩
    · rw [uIoc_of_le zero_le_one]
      exact Eventually.of_forall fun t ht w hw => inner_deriv (hball hw) ht
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_offCut.mem_nhds hz] with w hw
  exact li2_eq_core hw

theorem li2_deriv (hz : OffCut z) (h0 : z ≠ 0) :
    HasDerivAt li2 (-Complex.log (1 - z) / z) z := by
  apply (li2_deriv_integral hz).congr_deriv
  rw [eq_div_iff h0, mul_comm, ← intervalIntegral.integral_const_mul]
  simpa only [inner, kernel, ← mul_div_assoc, Complex.ofReal_one, one_mul, mul_one, div_one] using
    inner_eq_log hz (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩)

theorem li2_deriv_zero : HasDerivAt li2 1 0 := by
  simpa using li2_deriv_integral (z := 0) (by simp [OffCut])

theorem li2_continuousAt (hz : OffCut z) : ContinuousAt li2 z :=
  (li2_deriv_integral hz).continuousAt

theorem li2_differentiableOn : DifferentiableOn ℂ li2 {z | OffCut z} :=
  fun _ hz => (li2_deriv_integral hz).differentiableAt.differentiableWithinAt

end Li2Project
