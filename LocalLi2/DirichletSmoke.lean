module

import Li2Project.Conditional.Dirichlet

open Li2Project OAI.NumberTheory.Transcendence.MixedTate

#print DLIndex
#print DLIndex.val
#print DLIndex.catalan
#check @DLIndex.four_isPrimitive
#check @DLIndex.catalan_hasSum
#check @DLIndex.catalan_val_eq
#check @t4_of_dirichlet
#print axioms Li2Project.catalan_L_value
#print axioms Li2Project.catalan_hasSum
#print axioms Li2Project.t4_of_dirichlet
#print axioms Li2Project.catalan_transcendental_of_t4

example : DLIndex.catalan.val.val =
    ((∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) :=
  catalan_L_value
