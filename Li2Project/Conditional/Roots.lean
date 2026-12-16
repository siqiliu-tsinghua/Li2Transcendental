module

public import Li2Project.Analysis.Imaginary
public import Li2Project.Orbit.Comparison
public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Velocity

/-! The identity automorphism in the weight-two velocity formula
differentiates a cyclotomic value into four times its difference
with its complex conjugate. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence MixedTate Groups
open scoped ComplexConjugate

theorem root_velocity_of_polylog {V : GalC → CDer} (h : PolylogVelocity 2 V)
    {z : ℂ} (hz : z ∈ qbar) (hf : IsOfFinOrder z) (h1 : z ≠ 1) (hm : z ≠ -1) :
    V 1 (li2 z) = 4 * (li2 z - conj (li2 z)) := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hf.norm_eq_one.trans_ne one_ne_zero)
  let ξ := Units.mk0 z hn
  have ho : OffCut (ξ : ℂ) := fun e => False.elim (root_im_ne_zero hf h1 hm e)
  have hr : IsOfFinOrder ξ := by
    obtain ⟨n,hp,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hp,Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val]
    exact he
  have e := h.formula 1 1 (ξ := ξ) (η := ξ) rfl hz hr
  rw [← Period.li2_eq_pathLi ho] at e
  norm_num at e
  exact e

theorem root_transcendental_of_polylog (h : PolylogVelocityTheorem)
    {z : ℂ} (hz : z ∈ qbar) (hf : IsOfFinOrder z) (h1 : z ≠ 1) (hm : z ≠ -1) :
    Transcendental F1 (li2 z) := by
  obtain ⟨V,hV⟩ := h 2 le_rfl
  have hv : V 1 (li2 z) ≠ 0 := by
    rw [root_velocity_of_polylog hV hz hf h1 hm]
    exact mul_ne_zero (by norm_num) (root_difference_ne_zero hf h1 hm)
  exact fun ha => transcendental_over_constants (V 1) hv (ha.mono_base (hV.one 1))

end Li2Project
