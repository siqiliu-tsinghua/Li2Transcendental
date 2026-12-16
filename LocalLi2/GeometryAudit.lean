module

import Li2Project.Catalan.Transport
import Li2Project.Catalan.PathComparison
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis
import OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials

open Li2Project Li2Project.Magnus Li2Project.Symmetric Li2Project.Symmetric.Etale
open OAI.NumberTheory.Transcendence Curves

local instance : FreeLine := FreeLine.assembled
local instance : ProGalois := ProGalois.assembled

theorem comparison_checked : IsPathMatrix Paths.poles x y 2 PB := PB_spec
theorem power_checked :
    ∃ σ : Gal(ℂ/ℚ), KummerChoice σ ∧ coefficient σ ≠ 0 ∧
      ∀ n : ℕ, (action σ)^[n] (Δ ℤ_[2]) =
        Δ ℤ_[2] + n • (coefficient σ • skew ℤ_[2]) := by
  obtain ⟨σ,h⟩ := exists_kummerChoice
  exact ⟨σ, h, coefficient_ne h, action_iterate h⟩

#check @comparison_checked
#check @power_checked
#check @LoopD.DQual.assembled
#check @CoverReadyQual.assembled
#print axioms comparison_checked
#print axioms power_checked
#print axioms OAI.NumberTheory.Transcendence.Curves.Perfect.assembled
#print axioms OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled
#print axioms OAI.NumberTheory.Transcendence.LoopD.DQual.assembled
