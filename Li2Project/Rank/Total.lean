module

public import Li2Project.Rank.Degree
import OAI.NumberTheory.Transcendence.Fields.Core

/-! Add the contribution of an independent ground family. -/

public noncomputable section

namespace Li2Project.SymbolFamily
open OAI.NumberTheory.Transcendence IntermediateField Set

private theorem tower_aux {K E : Type} [Field K] [Field E] [Algebra K E]
    {B L : IntermediateField K E} (h : B ≤ L) :
    Algebra.trdeg K B + B.relDegree L = Algebra.trdeg K L := by
  have : FaithfulSMul B (extendScalars h) :=
    (faithfulSMul_iff_algebraMap_injective B (extendScalars h)).mpr (RingHom.injective _)
  rw [relDegree_of_le h, trdeg_add_eq]
  rfl

private theorem tower (B : IntermediateField qbar ℂ) (s : Set ℂ) :
    Algebra.trdeg qbar (B.adjoinSet s) =
      Algebra.trdeg qbar B + Algebra.trdeg B (adjoin B s) := by
  rw [← relDegree_adjoinSet]
  exact (tower_aux (B.le_adjoinSet s)).symm

theorem total {ι : Type*} {κ : Type} {x : ι → ℂ} {v : ι → SymbolSpace} {y : κ → ℂ}
    (a : SymbolFamily x v (adjoin qbar (range y))) (hy : AlgebraicIndependent qbar y)
    (hhi : adjoin qbar (range y) ≤ adjoin qbar (range pairLogs)) :
    Algebra.trdeg qbar (adjoin qbar (range (Sum.elim y x))) =
      Cardinal.mk κ + Module.rank ℚ (Submodule.span ℚ (range v)) := by
  rw [Set.Sum.elim_range, adjoin_union, ← adjoinSet_eq, tower, trdeg_adjoin_of_ai hy,
    a.trdeg_eq le_rfl hhi]

theorem total_finite {ι : Type*} {κ : Type} [Finite ι] [Fintype κ]
    {x : ι → ℂ} {v : ι → SymbolSpace} {y : κ → ℂ}
    (a : SymbolFamily x v (adjoin qbar (range y))) (hy : AlgebraicIndependent qbar y)
    (hhi : adjoin qbar (range y) ≤ adjoin qbar (range pairLogs)) :
    Algebra.trdeg qbar (adjoin qbar (range (Sum.elim y x))) =
      (↑(Fintype.card κ + Module.finrank ℚ (Submodule.span ℚ (range v))) : Cardinal) := by
  have := Module.Finite.span_of_finite ℚ (Set.finite_range v)
  rw [a.total hy hhi, Nat.cast_add, Module.finrank_eq_rank, Cardinal.mk_fintype]

end Li2Project.SymbolFamily
