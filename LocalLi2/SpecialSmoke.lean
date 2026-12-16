module

import Li2Project.Analysis.Special
import Li2Project.Algebra.Exceptional

open Li2Project Complex
local notation "k" => algebraicClosure ℚ ℂ

example : li2 ((↑(1/2 : ℚ)) : ℂ) = piC^2/12 - (Real.log 2 : ℂ)^2/2 := by
  push_cast
  exact li2_half

example : li2 (2 : ℂ) = piC^2/4 - I*piC*Real.log 2 ∧
    upper (2 : ℂ) = piC^2/4 + I*piC*Real.log 2 := ⟨li2_two,upper_two⟩

example : ¬AlgebraicIndependent k (piPair (li2 0)) ∧
    ¬AlgebraicIndependent k (piPair (upper 1)) ∧
    ¬AlgebraicIndependent k (piPair (li2 (-1))) := by
  exact ⟨by simpa only [Rat.cast_zero] using
      (dependent_exceptional (q := 0) (by norm_num)).1,
    by simpa only [Rat.cast_one] using (dependent_exceptional (q := 1) (by norm_num)).2,
    by simpa only [Rat.cast_neg,Rat.cast_one] using
      (dependent_exceptional (q := -1) (by norm_num)).1⟩

#check @li2_reflection
#print axioms Li2Project.li2_continuousOn_disk
#print axioms Li2Project.li2_continuousAt_one
#print axioms Li2Project.li2_reflection
#print axioms Li2Project.li2_half
#print axioms Li2Project.li2_two
#print axioms Li2Project.upper_two
#print axioms Li2Project.dependent_exceptional
