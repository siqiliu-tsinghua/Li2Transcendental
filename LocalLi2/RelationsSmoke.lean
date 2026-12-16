module

import Li2Project.Orbit.Relations
open Li2Project

#check @Preserves
#check @PreservesOver.select
#check @PreservesOver.subst
#check @moveOne
#check @moveOne_polynomial
#print axioms Li2Project.PreservesOver.univariate
#print axioms Li2Project.PreservesOver.subst
#print axioms Li2Project.moveOne
#print axioms Li2Project.moveOne_polynomial
#print axioms Li2Project.piPair_of_orbit

example {a b : ℂ} (h : b ≠ 0) (hp : Transcendental (algebraicClosure ℚ ℂ) piC)
    (hr : ∀ n : ℕ, Preserves (piPair a) (piPair (a - n * b))) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (piPair a) := by
  refine piPair_of_orbit hp _ ?_ hr
  intro m n e
  exact_mod_cast mul_right_cancel₀ h (sub_right_inj.mp e)
