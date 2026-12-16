module

public import Li2Project.Rank.Relative
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-! Exact cardinal-valued transcendence degree, including infinite
families. The basis is chosen among the original indices. -/

public noncomputable section

namespace Li2Project.LinearFamily
open OAI.NumberTheory.Transcendence IntermediateField Set

variable {R V : Type} [Field R] [Algebra R ℂ] [AddCommGroup V] [Module R V]
    {ι : Type*} {x : ι → ℂ} {v : ι → V}
    {B F K : IntermediateField qbar ℂ} (a : LinearFamily R x v B K)
    (hlo : B ≤ F) (hhi : F ≤ K)

include a hlo hhi

theorem trdeg_eq :
    Algebra.trdeg F (adjoin F (range x)) = Module.rank R (Submodule.span R (range v)) := by
  obtain ⟨κ,g,_,hspan,hi⟩ := exists_linearIndependent' R v
  have e : Fields.dSpan F (range x) = Fields.dSpan F (range (x ∘ g)) := by
    refine le_antisymm ?_ (Fields.dSpan_mono (range_comp_subset_range _ _))
    rw [Fields.dSpan_le_iff, range_comp]
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe, mem_acl, a.algebraic_iff hlo hhi, ← range_comp, hspan]
    exact Submodule.subset_span (mem_range_self _)
  have h := Fields.ai_iff_li_differential.mp ((a.comp g).sufficient hhi hi)
  rw [← Fields.rank_dSpan, e, Fields.dSpan_range, ← hspan]
  exact Cardinal.lift_injective ((Module.Basis.span h).mk_eq_rank.symm.trans
    (Module.Basis.span hi).mk_eq_rank)

theorem trdeg_eq_finrank [Finite ι] :
    Algebra.trdeg F (adjoin F (range x)) =
      (Module.finrank R (Submodule.span R (range v)) : Cardinal) := by
  have := Module.Finite.span_of_finite R (Set.finite_range v)
  rw [a.trdeg_eq hlo hhi, Module.finrank_eq_rank]

end Li2Project.LinearFamily
