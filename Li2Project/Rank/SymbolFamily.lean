module

public import Li2Project.Algebra.JointFamily
public import Li2Project.Arithmetic.Wedge
public import Li2Project.Rank.Fixes
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-! Relative derivations of a family of periods and linear maps out
of its symbols. The upper and lower bounds use different fixed fields. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence IntermediateField Set

def logField : IntermediateField qbar ℂ := adjoin qbar (range base)

theorem logField_le_pair : logField ≤ adjoin qbar (range pairLogs) := by
  apply adjoin.mono
  rintro _ ⟨_ | p, rfl⟩
  · exact ⟨.inl none, rfl⟩
  · exact ⟨.inr p, rfl⟩

theorem logField_le_constField {D : CDer} : logField ≤ D.constField ↔ Rank.Fixes D := by
  rw [logField, adjoin_le_iff, range_subset_iff]
  rfl

/-- Every derivation fixing B acts via a linear functional. Conversely
every such functional is realized by a derivation fixing K. The scalar
field is ℚ for symbols and ℂ for derivative coordinates. -/
structure LinearFamily (R : Type) [Field R] [Algebra R ℂ] {V : Type}
    [AddCommGroup V] [Module R V] {ι : Type*} (x : ι → ℂ) (v : ι → V)
    (B K : IntermediateField qbar ℂ) : Prop where
  factor (D : CDer) (h : B ≤ D.constField) :
    ∃ L : V →ₗ[R] ℂ, ∀ i, D (x i) = L (v i)
  realize (L : V →ₗ[R] ℂ) :
    ∃ D : CDer, K ≤ D.constField ∧ ∀ i, D (x i) = L (v i)

abbrev SymbolFamily {ι : Type*} (x : ι → ℂ) (v : ι → SymbolSpace)
    (B : IntermediateField qbar ℂ := logField)
    (K : IntermediateField qbar ℂ := adjoin qbar (range pairLogs)) :=
  LinearFamily ℚ x v B K

theorem LinearFamily.comp {ι κ : Type*} {R V : Type} [Field R] [Algebra R ℂ]
    [AddCommGroup V] [Module R V] {x : ι → ℂ} {v : ι → V}
    {B K : IntermediateField qbar ℂ}
    (a : LinearFamily R x v B K) (g : κ → ι) : LinearFamily R (x ∘ g) (v ∘ g) B K := by
  constructor
  · intro D h
    obtain ⟨L,e⟩ := a.factor D h
    exact ⟨L, fun i => e (g i)⟩
  · intro L
    obtain ⟨D,h,e⟩ := a.realize L
    exact ⟨D,h,fun i => e (g i)⟩

namespace SymbolFamily

variable {ι κ : Type*} {x : ι → ℂ} {v : ι → SymbolSpace}

theorem extend (L : SymbolSpace →ₗ[ℚ] ℂ) :
    ∃ f : (PrimePair → ℂ) →ₗ[ℂ] ℂ, ∀ w : SymbolSpace, f (fun j => (w j : ℂ)) = L w := by
  let b := Module.Free.chooseBasis ℚ SymbolSpace
  let c : SymbolSpace →ₗ[ℚ] (PrimePair → ℂ) :=
    LinearMap.pi fun j => (Algebra.linearMap ℚ ℂ).comp (LinearMap.proj j)
  obtain ⟨f, hf⟩ := Fields.exists_linearMap
    (independent_rat_coordinates (K := ℂ) b.linearIndependent) (L ∘ b)
  have e : (f.restrictScalars ℚ).comp c = L := b.ext hf
  exact ⟨f, fun w => LinearMap.congr_fun e w⟩

theorem of_coordinates {K : IntermediateField qbar ℂ}
    (up : ∀ D : CDer, Rank.Fixes D →
      ∃ L : SymbolSpace →ₗ[ℚ] ℂ, ∀ i, D (x i) = L (v i))
    (lo : ∀ u : PrimePair, ∃ D : CDer, K ≤ D.constField ∧
      ∀ i, D (x i) = (v i u : ℂ)) : SymbolFamily x v logField K := by
  refine ⟨fun D h => up D (logField_le_constField.mp h), fun L => ?_⟩
  obtain ⟨f, hf⟩ := extend L
  choose E hp he using lo
  refine ⟨CDer.combine f E, ?_, fun i => ?_⟩
  · intro z hz
    change CDer.combine f E z = 0
    rw [CDer.combine_apply, show (fun u => E u z) = 0 from funext fun u => hp u hz, map_zero]
  · rw [CDer.combine_apply, ← hf]
    exact congrArg f (funext fun u => he u i)

variable {B K : IntermediateField qbar ℂ}

theorem comp (a : SymbolFamily x v B K) (g : κ → ι) :
    SymbolFamily (x ∘ g) (v ∘ g) B K :=
  LinearFamily.comp a g

theorem combinations (a : SymbolFamily x v B K) (c : κ → ι →₀ ℚ) :
    SymbolFamily (fun j => Finsupp.linearCombination ℚ x (c j))
      (fun j => Finsupp.linearCombination ℚ v (c j)) B K := by
  constructor
  · intro D h
    obtain ⟨L,e⟩ := a.factor D h
    refine ⟨L, fun j => ?_⟩
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Derivation.map_smul,
      map_smul, e]
  · intro L
    obtain ⟨D,h,e⟩ := a.realize L
    refine ⟨D,h,fun j => ?_⟩
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Derivation.map_smul,
      map_smul, e]

end SymbolFamily
end Li2Project
