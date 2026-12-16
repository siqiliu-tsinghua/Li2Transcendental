module

public import Li2Project.Algebra.Pair
public import Li2Project.Analysis.Series

/-! Each of the three exceptions to T2 is necessary for both choices of boundary value. -/

public noncomputable section

namespace Li2Project
open IntermediateField
local notation "k" => algebraicClosure ℚ ℂ

theorem dependent_piPair {w : ℂ} (h : w ∈ adjoin k {piC}) :
    ¬AlgebraicIndependent k (piPair w) := by
  intro hai
  exact ((piPair_iff w).mp hai).2 (isAlgebraic_algebraMap (A := ℂ)
    (⟨w,h⟩ : adjoin k {piC}))

theorem dependent_exceptional {q : ℚ} (h : q = 0 ∨ q = 1 ∨ q = -1) :
    ¬AlgebraicIndependent k (piPair (li2 q)) ∧
    ¬AlgebraicIndependent k (piPair (upper q)) := by
  let F := adjoin k ({piC} : Set ℂ)
  have hp : piC ∈ F := subset_adjoin k {piC} (Set.mem_singleton _)
  have he : upper q = li2 q := by
    rcases h with rfl|rfl|rfl
    · simp
    · simp [upper,piC]
    · exact upper_off_cut (by norm_num [OffCut])
  rw [he,and_self]
  apply dependent_piPair
  rcases h with rfl|rfl|rfl
  · simp
  · rw [Rat.cast_one,li2_one]
    exact F.div_mem (F.pow_mem hp 2) (F.natCast_mem 6)
  · rw [Rat.cast_neg,Rat.cast_one,li2_neg_one]
    exact F.neg_mem (F.div_mem (F.pow_mem hp 2) (F.natCast_mem 12))

end Li2Project
