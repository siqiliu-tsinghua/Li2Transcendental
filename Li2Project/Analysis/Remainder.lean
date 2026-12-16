module

public import Li2Project.Analysis.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.ZetaValues

/-! A direct error estimate for the finite geometric expansion of the double
integral. It includes the unit circle except for the separately defined value at 1. -/

public noncomputable section

namespace Li2Project
open Set Filter MeasureTheory
open scoped Topology

variable {z : ℂ} {s t : ℝ}

theorem denominator_bound (hz : OffCut z) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      c ≤ ‖1 - (s : ℂ) * t * z‖ := by
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (f := fun r : ℝ => ‖1 - (r : ℂ)*z‖) (by fun_prop)
  refine ⟨_,norm_pos_iff.mpr (sub_ne_zero.mpr (hz.scale hr).ne_one.symm),?_⟩
  intro s hs t ht
  rw [← Complex.ofReal_mul]
  exact hm (unit_mul_mem hs ht)

private theorem integrate_estimate (N : ℕ) (f : ℝ → ℂ) (a : ℕ → ℂ) (C : ℝ)
    (hf : IntervalIntegrable f volume 0 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t - ∑ n ∈ Finset.range N, a n * (t : ℂ)^n‖ ≤ C * t^N) :
    ‖(∫ t in (0 : ℝ)..1, f t) -
      ∑ n ∈ Finset.range N, a n / ((n : ℂ)+1)‖ ≤ C / ((N : ℝ)+1) := by
  let g (t : ℝ) := ∑ n ∈ Finset.range N, a n * (t : ℂ)^n
  have hg : IntervalIntegrable g volume 0 1 :=
    (show Continuous g by unfold g; fun_prop).intervalIntegrable _ _
  have he : (∫ t in (0 : ℝ)..1, g t) = ∑ n ∈ Finset.range N, a n / ((n : ℂ)+1) := by
    unfold g
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n _
      rw [intervalIntegral.integral_const_mul]
      simp_rw [← Complex.ofReal_pow]
      rw [intervalIntegral.integral_ofReal,integral_pow]
      simp [div_eq_mul_inv]
    · exact fun n _ => (show Continuous (fun t : ℝ => a n * (t : ℂ)^n) by
        fun_prop).intervalIntegrable _ _
  rw [← he,← intervalIntegral.integral_sub hf hg]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => C*t^N) zero_le_one
    (ae_of_all _ fun t ht => h t (Ioc_subset_Icc_self ht))
    ((show Continuous (fun t : ℝ => C*t^N) by fun_prop).intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp [div_eq_mul_inv]

theorem kernel_remainder (hz : OffCut z) (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (N : ℕ) :
    kernel z s t - (∑ n ∈ Finset.range N, z^(n+1)*(s : ℂ)^n*(t : ℂ)^n) =
      z * ((s : ℂ)*t*z)^N / (1-(s : ℂ)*t*z) := by
  let x : ℂ := s*t*z
  have he : (∑ n ∈ Finset.range N, z^(n+1)*(s : ℂ)^n*(t : ℂ)^n) =
      z * ∑ n ∈ Finset.range N, x^n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by simp only [x,pow_succ,mul_pow]; ring
  rw [he,kernel]
  change z/(1-x) - z*_ = z*x^N/(1-x)
  have h0 : 1-x ≠ 0 := denom_ne_zero hz hs ht
  rw [eq_div_iff h0,sub_mul,div_mul_cancel₀ _ h0,mul_assoc,geom_sum_mul_neg]
  ring

/-- The constant is uniform in the number of terms, also for z = i and z = −1. -/
theorem li2_remainder (hz : OffCut z) (hle : ‖z‖ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ‖li2 z - ∑ n ∈ Finset.range N, z^(n+1)/((n : ℂ)+1)^2‖ ≤ C / ((N : ℝ)+1)^2 := by
  obtain ⟨c,hc,hd⟩ := denominator_bound hz
  refine ⟨1/c,by positivity,?_⟩
  intro N
  have hi (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖inner z s - ∑ n ∈ Finset.range N, z^(n+1)/((n : ℂ)+1)*(s : ℂ)^n‖ ≤
        1/c/((N : ℝ)+1)*s^N := by
    have he := integrate_estimate N (kernel z s) (fun n => z^(n+1)*(s : ℂ)^n)
      (1/c*s^N) (integrable_kernel hz hs)
    rw [inner,div_mul_eq_mul_div]
    simp_rw [show ∀ a b d : ℂ, a/b*d = a*d/b from fun _ _ _ => div_mul_eq_mul_div ..]
    apply he
    intro t ht
    rw [kernel_remainder hz hs ht,norm_div,norm_mul,norm_pow,norm_mul,norm_mul,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hs.1,abs_of_nonneg ht.1]
    have hmul : 0 ≤ s*t := mul_nonneg hs.1 ht.1
    calc
      _ ≤ 1 * (s*t)^N / c := div_le_div₀ (by positivity)
        (mul_le_mul hle (pow_le_pow_left₀ (mul_nonneg hmul (norm_nonneg z))
          (mul_le_of_le_one_right hmul hle) _) (by positivity) zero_le_one)
        hc (hd s hs t ht)
      _ = _ := by rw [mul_pow]; ring
  rw [li2_eq_core hz,core]
  simp_rw [show ∀ a b : ℂ, a/b^2 = a/b/b from fun a b => by rw [div_div,pow_two]]
  rw [pow_two,← div_div]
  exact integrate_estimate N (inner z) (fun n => z^(n+1)/((n : ℂ)+1))
    (1/c/((N : ℝ)+1)) (integrable_core hz) hi

theorem li2_hasSum_integral (hz : OffCut z) (hle : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ => z ^ (n+1) / ((n : ℂ)+1)^2) (li2 z) := by
  have hs : Summable (fun n : ℕ => z ^ (n+1) / ((n : ℂ)+1)^2) := by
    apply (hasSum_zeta_two.summable.comp_injective Nat.succ_injective).of_norm_bounded
    intro n
    rw [Function.comp_apply,← Nat.cast_succ,norm_div,norm_pow,norm_pow,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hle) (sq_nonneg _)
  rw [hs.hasSum_iff_tendsto_nat,tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨C,_,hb⟩ := li2_remainder hz hle
  have ht : Tendsto (fun n : ℕ => C / ((n : ℝ)+1)^2) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n+1)^2) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat C).comp h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (norm_sub_rev ..).le.trans (hb n)) ht

end Li2Project
