module

import Li2Project.Analysis.Branch
open Li2Project Complex Filter
open scoped Topology

#check @li2_inversion
#check @li2_lower_limit
#check @li2_upper_limit
#print axioms Li2Project.li2_inversion
#print axioms Li2Project.li2_lower_limit
#print axioms Li2Project.li2_upper_limit
#print axioms Li2Project.jump_on_cut

example : Tendsto li2 (𝓝[{z : ℂ | z.im < 0}] 2) (𝓝 (li2 2)) := by
  simpa using li2_lower_limit (x := 2) (by norm_num)

example : Tendsto li2 (𝓝[{z : ℂ | 0 < z.im}] 2) (𝓝 (upper 2)) := by
  simpa using li2_upper_limit (x := 2) (by norm_num)

example : (li2 2).im < 0 := by
  have h := li2_on_cut_im (x := 2) (by norm_num)
  push_cast at h
  exact h.trans_lt (neg_lt_zero.mpr (mul_pos Real.pi_pos (Real.log_pos (by norm_num))))
