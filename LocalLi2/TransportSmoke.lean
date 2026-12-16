module

import Li2Project.Catalan.Transport
import Li2Project.Catalan.PathComparison

open Li2Project Li2Project.Symmetric Li2Project.Symmetric.Etale Li2Project.Magnus
open OAI.NumberTheory.Transcendence Curves

#check @action_spec
#check @prefix_loop
#check @action_transport
#check @action_parity
#print axioms Li2Project.Symmetric.Etale.prefix_loop
#print axioms Li2Project.Symmetric.Etale.action_eq
#print axioms Li2Project.Symmetric.Etale.action_transport
#print axioms Li2Project.Symmetric.Etale.action_parity
#print axioms Li2Project.Symmetric.Etale.action_iterate
#print axioms Li2Project.Magnus.map_shear

example [FreeLine] [ProGalois] :
    ∃ σ : Gal(ℂ/ℚ), KummerChoice σ ∧ coefficient σ ≠ 0 ∧
      PadicInt.toZModPow 1 (coefficient σ) = 1 ∧
      ∀ n : ℕ, (action σ)^[n] (Δ ℤ_[2]) =
        Δ ℤ_[2] + n • (coefficient σ • skew ℤ_[2]) := by
  obtain ⟨σ, h⟩ := exists_kummerChoice
  exact ⟨σ, h, coefficient_ne h, (action_parity h).2.2.1, action_iterate h⟩
