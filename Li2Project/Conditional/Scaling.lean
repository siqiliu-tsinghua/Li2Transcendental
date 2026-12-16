module

public import Li2Project.Orbit.Scaling

/-! The one-step scaling argument of §5.1. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence Scaling MvPolynomial

theorem transcendental_of_preserves_ne {ι : Type} {x y : ι → ℂ}
    (h : Preserves x y) (i : ι) (hne : y i ≠ x i) : Transcendental ℚ (x i) := by
  intro ha
  let c : qbar := ⟨x i,mem_algebraicClosure_iff.mpr ha⟩
  have hz : aeval x (X i - C c) = 0 := by
    rw [map_sub,aeval_X,aeval_C]
    exact sub_self _
  have he := h _ hz
  rw [map_sub,aeval_X,aeval_C] at he
  exact hne (sub_eq_zero.mp he)

theorem t1_of_scaling (h : Preserves value (scaled 2)) : T1 := by
  have hw (i : Coord) (hi : degree i = 2) (hne : value i ≠ 0) : Transcendental ℚ (value i) := by
    apply transcendental_of_preserves_ne h
    rw [scaled_eq]
    change value i * 2 ^ degree i ≠ value i
    rw [hi,ne_eq,← sub_eq_zero,← mul_sub_one]
    exact mul_ne_zero hne (by norm_num)
  intro z ha hz
  have hq : z ∈ qbar := mem_algebraicClosure_iff.mpr ha
  have hu : Transcendental ℚ (upper z) :=
    hw (.upperValue ⟨z,hq⟩) rfl (star_ne_zero.mpr (li2_ne_zero (star_ne_zero.mpr hz)))
  refine ⟨?_,hu⟩
  by_cases he : z = 1
  · subst z
    rwa [show upper 1 = li2 1 by simp [upper,piC]] at hu
  exact hw (.dilog ⟨z,hq,hz,he⟩ 0 2) rfl (li2_ne_zero hz)

end Li2Project
