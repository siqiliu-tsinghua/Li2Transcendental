module

import Li2Project.Catalan.InertiaAction

open Li2Project Li2Project.Symmetric Li2Project.Symmetric.Etale Li2Project.Magnus
open OAI.NumberTheory.Transcendence Curves

#check @correction_zero
#check @correction_one
#check @inertia_sub
#check @push_pure
#print axioms Li2Project.Symmetric.Etale.Rel.reflect
#print axioms Li2Project.Symmetric.Etale.Rel.invert
#print axioms Li2Project.Symmetric.Etale.defect_words
#print axioms Li2Project.Symmetric.Etale.Rel.change_base
#print axioms Li2Project.Symmetric.Etale.push_pure
#print axioms Li2Project.Symmetric.Etale.inertia_sub
#print axioms Li2Project.Symmetric.Etale.inertia_one_fixed

example [FreeLine] [ProGalois] :
    ∃ σ : Gal(ℂ/ℚ), KummerChoice σ ∧
      push σ x x (positiveBasis.betti ℤ_[2] 2 loopZero) -
        positiveBasis.betti ℤ_[2] 2 loopZero = radialShift σ • skew ℤ_[2] ∧
      PadicInt.toZModPow 1 (radialShift σ) = 1 ∧
      push σ x x (positiveBasis.betti ℤ_[2] 2 (loop true)) =
        positiveBasis.betti ℤ_[2] 2 (loop true) := by
  obtain ⟨σ,hs⟩ := exists_kummerChoice
  exact ⟨σ, hs, inertia_sub hs, hs.logB_odd, inertia_one_fixed hs⟩
