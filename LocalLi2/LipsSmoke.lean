module

import Li2Project.Dilog.Lips

open Li2Project OAI.NumberTheory.Transcendence

#check @independent_lips
#check @independent_lips_iff

example : AlgebraicIndependent qbar (fun b : Bool => if b then upper 2 else li2 2) := by
  have ha : IsAlgebraic ℚ (2 : ℂ) := by simpa using isAlgebraic_ratCast ℚ 2
  exact (independent_lips_iff ha).mpr (by norm_num)

example : upper 2 + li2 2 = piC^2 / 2 := by
  rw [upper_two,li2_two]
  ring

example : ¬AlgebraicIndependent qbar (fun b => branchValue b 1) := by
  rw [independent_lips_iff isAlgebraic_one]
  norm_num

example : ¬AlgebraicIndependent qbar (fun b => branchValue b Complex.I) := by
  rw [independent_lips_iff (Complex.isIntegral_I ℚ).isAlgebraic]
  norm_num

#print axioms Li2Project.independent_bool_of_det
#print axioms Li2Project.cut_residual_ne
#print axioms Li2Project.independent_lips
#print axioms Li2Project.independent_lips_iff
