module

import Li2Project.Orbit.Descent
import Li2Project.Orbit.Matrix

open Li2Project OAI.NumberTheory.Transcendence

#check @descent
#check @power_fixes
#check @preserves_line
#check @PreservesOver.columns
#print axioms Li2Project.descent
#print axioms Li2Project.power_fixes
#print axioms Li2Project.preserves_line
#print axioms Li2Project.PreservesOver.columns

example (σ : Gal(ℂ/ℚ)) {ι : Type} (f : MvPolynomial ι qbar) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ Complex.I ∈ K ∧
    (∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, galRes (σ ^ (m*n)) ∈ GK K) ∧
    ∃ g : MvPolynomial ι K, ∀ x : ι → ℂ, MvPolynomial.aeval x g = MvPolynomial.aeval x f := by
  obtain ⟨K,hK,hi,q,hq⟩ := descent f
  exact ⟨K,hK,hi,power_fixes K σ,q,hq⟩
