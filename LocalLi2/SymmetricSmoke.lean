module

import Li2Project.Catalan.SymmetricPaths

open Li2Project Li2Project.Symmetric Li2Project.Paths
open OAI.NumberTheory.Transcendence
#check @AB_gamma
#check @AB_delta
#print axioms Li2Project.Symmetric.radial_smooth
#print axioms Li2Project.Symmetric.circle_smooth
#print axioms Li2Project.Symmetric.A_gamma
#print axioms Li2Project.Symmetric.B_gamma
#print axioms Li2Project.Symmetric.AB_delta
#print axioms Li2Project.Symmetric.AB_loopZero

example : A (gamma true) = tatePeriod / 2 := A_gamma true
example : A (gamma false) = -(tatePeriod / 2) := A_gamma false
example : A (gamma true) + A (gamma false) = 0 := by simp [A_gamma]
example : AB (gamma true) + AB (gamma false) ≠ 0 := by
  rw [AB_delta]
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr catalan_ne_zero)
