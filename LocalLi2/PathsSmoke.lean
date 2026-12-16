module

import Li2Project.Analysis.Paths

open Li2Project.Paths
open OAI.NumberTheory.Transcendence.Curves

#check @integral_AB
#print axioms Li2Project.Paths.AB_trans
#print axioms Li2Project.Paths.exp_A
#print axioms Li2Project.Paths.exp_neg_B
#print axioms Li2Project.Paths.integral_B
#print axioms Li2Project.Paths.integral_AB

example (x y z : X) (γ : πpath x y) (δ : πpath y z) :
    AB (γ.trans δ) - AB γ - AB δ = A δ * B γ := by
  rw [AB_trans]
  ring
