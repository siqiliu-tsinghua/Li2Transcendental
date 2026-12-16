module

public import Li2Project.Rank.PathScore
import Mathlib.Analysis.Complex.IsIntegral
import Li2Project.Bridge.Realization

/-! Apply the path law over ℚ(i). All required inputs are assembled. -/

@[expose] public noncomputable section

namespace Li2Project.Rank
open NumberField IntermediateField
open OAI.NumberTheory.Transcendence MixedTate MT PathSpan

attribute [local instance] Bridge.ensemble

abbrev K := ℚ⟮Complex.I⟯

theorem rational_path_law (D : CDer) :
    ∃ (J : Type) (d : ObsData K J) (Φ : Table J →ₗ[ℂ] ℂ), PathLaw D d Φ := by
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional
    (Complex.isIntegral_I ℚ)
  have : NumberField K := {}
  have : IsTotallyComplex K := KStage.complex_of_sq
    (⟨Complex.I, mem_adjoin_simple_self _ _⟩ : K) (Subtype.ext Complex.I_sq)
  exact path_law (algebraMap K ℂ) D

end Li2Project.Rank
