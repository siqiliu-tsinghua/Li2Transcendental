module

public import Li2Project.Rank.Relative
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-! Scalar and linear relations read from a symbol family. -/

public noncomputable section

namespace Li2Project.SymbolFamily
open OAI.NumberTheory.Transcendence IntermediateField Set

variable {ι κ : Type*} {x : ι → ℂ} {v : ι → SymbolSpace}
    {B F K : IntermediateField qbar ℂ}

theorem algebraic_iff_zero (a : SymbolFamily x v B K) (hlo : B ≤ F)
    (hhi : F ≤ K) (i : ι) :
    IsAlgebraic F (x i) ↔ v i = 0 := by
  have h := (a.comp (fun _ : Unit => i)).independent_iff hlo hhi
  rw [algebraicIndependent_unique_type_iff, linearIndependent_unique_iff] at h
  exact not_iff_not.mp h

theorem algebraic_rat_iff_zero (a : SymbolFamily x v ⊥ K) (i : ι) :
    IsAlgebraic ℚ (x i) ↔ v i = 0 := by
  constructor
  · intro h
    funext u
    obtain ⟨D,_,e⟩ := a.realize ((Algebra.linearMap ℚ ℂ).comp (LinearMap.proj u))
    have g := FieldDerivation.deriv_zero_of_isAlgebraic D h
    rw [e] at g
    exact (algebraMap ℚ ℂ).injective (g.trans (map_zero _).symm)
  · intro h
    apply FieldDerivation.isAlgebraic_iff_deriv_zero.mpr
    intro D
    obtain ⟨L,e⟩ := a.factor D bot_le
    rw [e, h, map_zero]

theorem residual (a : SymbolFamily x v B K) (i : ι) (g : κ → ι) :
    SymbolFamily
      (fun c => x i - Finsupp.linearCombination ℚ (x ∘ g) c)
      (fun c => v i - Finsupp.linearCombination ℚ (v ∘ g) c) B K := by
  classical
  have h := a.combinations (fun c : κ →₀ ℚ => Finsupp.single i 1 - c.mapDomain g)
  simpa only [map_sub, Finsupp.linearCombination_single, one_smul,
    Finsupp.linearCombination_mapDomain] using h

end Li2Project.SymbolFamily
