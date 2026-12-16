module

import Li2Project.Dilog.RationalLips

open Li2Project OAI.NumberTheory.Transcendence IntermediateField

#check @pi_lips_iff
#check @pi_ratLips_iff
#check @ratLips_iff

example (q : ℚ) : AlgebraicIndependent piField (fun b => ratValue b q) ↔ 1 < q ∧ q ≠ 2 :=
  rat_lips_singleton_iff q (subset_adjoin _ _ (Set.mem_singleton _)) piField_le_zetaConstants

example : ¬ AlgebraicIndependent piField (fun b => ratValue b 2) := by
  intro h
  have hp : piC ∈ piField := subset_adjoin _ _ (Set.mem_singleton _)
  exact ((rat_lips_singleton_iff 2 hp piField_le_zetaConstants).mp h).2 rfl

example : AlgebraicIndependent zetaConstants (fun b => ratValue b (5/3)) := by
  rw [rat_lips_singleton_iff _ pi_mem_zetaConstants le_rfl]
  norm_num

example : AlgebraicIndependent zetaConstants (fun b => ratValue b 3) := by
  rw [rat_lips_singleton_iff _ pi_mem_zetaConstants le_rfl]
  norm_num

#print axioms Li2Project.logs_of_lips
#print axioms Li2Project.lower_of_lips
#print axioms Li2Project.lips_of_lower
#print axioms Li2Project.pi_lips_iff
#print axioms Li2Project.pi_ratLips_iff
#print axioms Li2Project.rat_lips_singleton_iff
