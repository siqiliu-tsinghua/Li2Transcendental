module

import Li2Project.Catalan.Columns
open Li2Project Li2Project.Symmetric Li2Project.Magnus
open OAI.NumberTheory.Transcendence Curves

#check @seven
#check @J_cube
#check @inverse_formula
#check @loopZero_positive
#check @AB_secondCol
#print axioms Li2Project.Magnus.seven
#print axioms Li2Project.Magnus.J_sq
#print axioms Li2Project.Magnus.J_cube
#print axioms Li2Project.Magnus.inverse_formula
#print axioms Li2Project.Symmetric.loopZero_positive
#print axioms Li2Project.Symmetric.delta_AB
#print axioms Li2Project.Symmetric.secondCol_eq
#print axioms Li2Project.Symmetric.AB_secondCol

example [FreeLine] : -(secondCol false true [false,true]) = -tatePeriod ^ 2 :=
  AB_secondCol false true
example [FreeLine] : -(secondCol true false [false,true]) = 0 :=
  AB_secondCol true false

example : (Series.X false * Series.X true : M ℤ) ≠ Series.X true * Series.X false := by
  intro h
  have h' := congrArg (fun f : M ℤ => f [false,true]) h
  simp [X_mul_X] at h'
