module

import Li2Project.Conditional.Geometric
import Li2Project.Algebra.Base

open Li2Project OAI.NumberTheory.Transcendence
open MixedTate Curves

#check @weight_of_geometric
#check @prime_action_of_geometric
#check @t1_of_weight
#print axioms Li2Project.li2_ne_zero
#print axioms Li2Project.jump_on_cut
#print axioms Li2Project.weight_of_geometric
#print axioms Li2Project.prime_action_of_geometric
#print axioms Li2Project.t1_of_weight

/-- Only OAI's geometric inputs remain. No numerical action is postulated. -/
example [FreeLine] [OneKummerTheory] [GeometricGeneric] (hp : MTPaths)
    (hg : MTGeo) (ho : OneGeometric) : T1 ∧ T2 ∧ T3 := by
  obtain ⟨D, hπ, hlog, hoff⟩ := weight_of_geometric hp hg ho
  have act := prime_action_of_geometric hp hg ho base_independent
  exact ⟨t1_of_weight D hπ hlog hoff, t2_of_prime_action piC_transcendental act,
    t3_of_prime_action base_independent act⟩
