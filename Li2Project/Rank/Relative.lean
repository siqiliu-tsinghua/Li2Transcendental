module

public import Li2Project.Rank.SymbolFamily
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-! The algebraic dependencies over a field containing the required logarithms
are exactly the linear dependencies of the vectors when
the coordinate derivations fix the entire field. -/

public noncomputable section

namespace Li2Project.LinearFamily
open OAI.NumberTheory.Transcendence IntermediateField Set

variable {R V : Type} [Field R] [Algebra R ℂ] [AddCommGroup V] [Module R V]
    {ι : Type*} {x : ι → ℂ} {v : ι → V}
    {B F K : IntermediateField qbar ℂ} (a : LinearFamily R x v B K)
    (hlo : B ≤ F) (hhi : F ≤ K)

include a hlo in
theorem necessary (hi : AlgebraicIndependent F x) : LinearIndependent R v := by
  classical
  refine linearIndependent_iff'.mpr fun s c hc i hi' => ?_
  obtain ⟨D,hD⟩ := FieldDerivation.derivation_of_independent hi
    (fun j => if j = i then 1 else 0)
  have hd : B ≤ CDer.constField (D.restrictScalars ℚ) :=
    fun z hz => D.map_algebraMap ⟨z,hlo hz⟩
  obtain ⟨L,hL⟩ := a.factor _ hd
  have e := congrArg L hc
  simp only [map_sum, map_smul, ← hL, Derivation.restrictScalars_apply, hD, map_zero] at e
  simpa [Algebra.smul_def, hi'] using e

include a hhi in
theorem sufficient (hi : LinearIndependent R v) : AlgebraicIndependent F x := by
  refine CDer.algebraicIndependent fun y => ?_
  obtain ⟨L,hL⟩ := Fields.exists_linearMap hi y
  obtain ⟨D,hD,e⟩ := a.realize L
  exact ⟨D,hhi.trans hD, fun i => (e i).trans (hL i)⟩

include a hlo hhi

theorem independent_iff : AlgebraicIndependent F x ↔ LinearIndependent R v :=
  ⟨a.necessary hlo, a.sufficient hhi⟩

theorem algebraic_iff (s : Set ι) (i : ι) :
    IsAlgebraic (adjoin F (x '' s)) (x i) ↔ v i ∈ Submodule.span R (v '' s) := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨f,hnz,hker⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨D,hD,e⟩ := a.realize ((Algebra.linearMap R ℂ).comp f)
    have hd : F ≤ D.constField := hhi.trans hD
    have z : D (x i) = 0 := by
      apply FieldDerivation.deriv_zero_of_isAlgebraic_adjoin
        (D := D.over (K := F) (fun u => hd u.property)) h
      rintro _ ⟨j,hj,rfl⟩
      have hz : f (v j) = 0 := hker (Submodule.subset_span (mem_image_of_mem v hj))
      change D (x j) = 0
      rw [e, LinearMap.comp_apply, hz, map_zero]
    rw [e, LinearMap.comp_apply] at z
    exact hnz ((algebraMap R ℂ).injective (z.trans (map_zero _).symm))
  · intro h
    apply FieldDerivation.isAlgebraic_iff_deriv_zero.mpr
    intro D
    have hd : B ≤ CDer.constField (D.restrictScalars ℚ) :=
      fun z hz => D.map_algebraMap (algebraMap F (adjoin F (x '' s)) ⟨z,hlo hz⟩)
    obtain ⟨L,e⟩ := a.factor _ hd
    have hker : Submodule.span R (v '' s) ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← e, Derivation.restrictScalars_apply]
      exact D.map_algebraMap ⟨_, subset_adjoin _ _ (mem_image_of_mem x hj)⟩
    exact (e i).trans (hker h)

end Li2Project.LinearFamily
