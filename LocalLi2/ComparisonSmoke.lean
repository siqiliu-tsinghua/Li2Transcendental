module

import Li2Project.Orbit.Comparison

open Li2Project Li2Project.Period
open OAI.NumberTheory.Transcendence Curves

#check @li2_eq_pathLi
#check @weight_li2
#check @derivative_li2
#print axioms Li2Project.denom_ne_zero
#print axioms Li2Project.integrable_core
#print axioms Li2Project.mul_inner
#print axioms Li2Project.Period.li2_eq_pathLi
#print axioms Li2Project.Period.adjacent_velocity
#print axioms Li2Project.Period.weight_li2
#print axioms Li2Project.Period.derivative_li2

example : li2 (1/3) = pathLi 1 (Units.mk0 (1/3) (by norm_num)) := by
  refine li2_eq_pathLi (ξ := Units.mk0 (1/3) (by norm_num)) ?_
  change OffCut (1 / 3 : ℂ)
  intro _
  norm_num

example : li2 Complex.I = pathLi 1 (Units.mk0 Complex.I Complex.I_ne_zero) := by
  refine li2_eq_pathLi (ξ := Units.mk0 Complex.I Complex.I_ne_zero) ?_
  change OffCut Complex.I
  intro _
  norm_num

-- This point cannot be handled by an absolutely convergent power series.
example : li2 (-2) = pathLi 1 (Units.mk0 (-2) (by norm_num)) := by
  refine li2_eq_pathLi (ξ := Units.mk0 (-2) (by norm_num)) ?_
  change OffCut (-2 : ℂ)
  intro _
  norm_num
