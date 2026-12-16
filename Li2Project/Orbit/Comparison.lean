module

public import Li2Project.Analysis.Integral
public import Li2Project.Orbit.Inertia

/-!
Compare the integral definition with the actual Betti column. This uses the
regularized endpoint limits, so no ordinary path starts at a puncture.
-/

public noncomputable section

namespace Li2Project.Period
open OAI.NumberTheory.Transcendence
open Curves MixedTate Filter Set
open Curves.Series Curves.Tangent
open scoped Topology

variable {ξ : ℂˣ}

/-- The segment from zero to one misses the second pole for every off-cut argument. -/
theorem clear_of_offCut (h : OffCut ξ) : Clear (liPole ξ) := by
  intro t ht
  rw [mem_poleDomain]
  intro b
  cases b with
  | false => rw [liPole_false]; exact_mod_cast ht.1.ne'
  | true =>
    rw [liPole_true]
    intro he
    exact (h.scale (mem_Icc_of_Ioo ht)).ne_one (by rw [he, inv_mul_cancel₀ ξ.ne_zero])

theorem forward_true (hc : Clear (liPole ξ)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    forward (liPole ξ) t [true] = Complex.log (1 - (t : ℂ) * ξ) := by
  rw [forward, frame_letter _ _ (hc.slit_zero ht), liPole_true,
    ite_eq_right (inv_ne_zero ξ.ne_zero).symm]
  congr 1
  field_simp
  ring

theorem straight_true (h : OffCut ξ) :
    straight (liPole ξ) [true] = Complex.log (1 - ξ) := by
  have hc := clear_of_offCut h
  have hn : liPole ξ true ≠ 1 := by simpa using h.ne_one
  have hl : Tendsto (fun t : ℝ => Complex.log (1 - (t : ℂ) * ξ))
      (𝓝[<] 1) (𝓝 (Complex.log (1 - ξ))) := by
    apply (continuousAt_clog (offCut_iff.mp h)).tendsto.comp
    simpa using! ((continuousAt_const (y := (1 : ℂ))).sub
      (Complex.continuous_ofReal.continuousAt.mul_const (ξ : ℂ))).tendsto.mono_left
        (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Iio 1))
  refine tendsto_nhds_unique_of_eventuallyEq (forward_tendsto_one hc true [] hn) hl ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
  exact forward_true hc ht

theorem li2_eq_pathLi (h : OffCut ξ) : li2 ξ = pathLi 1 ξ := by
  have hc := clear_of_offCut h
  let F := fun t : ℝ => -forward (liPole ξ) t [false, true]
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (inner ξ t) t := by
    intro t ht
    rw [inner_eq_log h ⟨ht.1, ht.2.le⟩]
    have hf := (forward_deriv_cons hc ht false [true]).neg
    rw [liPole_false, sub_zero, forward_true hc ht, ← neg_div] at hf
    exact hf
  have ha : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simpa [F] using (forward_tendsto_zero (liPole ξ) [false,true] true (by simp) (by simp)).neg
  have hb : Tendsto F (𝓝[<] 1) (𝓝 (pathLi 1 ξ)) :=
    (forward_tendsto_one hc false [true] (by simp)).neg
  rw [li2_eq_core h, core, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    zero_lt_one hd (integrable_core h) ha hb, sub_zero]

variable [FreeLine] {D E : CDer}

theorem weight_li2 (h : OffCut ξ)
    (hD : (block ξ).toSys.velocity D = (block ξ).toSys.wtInf id) :
    D (li2 ξ) = -4 * li2 ξ := by
  rw [li2_eq_pathLi h]
  exact weight_pathLi (clear_of_offCut h) hD

theorem derivative_li2 (hz : OffCut ξ)
    (h : (block ξ).toSys.VelocityPart id (-2) D E) (hπ : E piC = 0) :
    E (li2 ξ) = E (Complex.log ξ) * logB ξ := by
  rw [li2_eq_pathLi hz, derivative_pathLi (clear_of_offCut hz) h hπ, straight_true hz]
  rfl

end Li2Project.Period
