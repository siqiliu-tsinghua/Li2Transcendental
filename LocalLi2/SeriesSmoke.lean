import Li2Project.Catalan.Series
import Li2Project.Analysis.Derivative

open Li2Project Complex

#check @li2_hasSum
#check @li2_deriv
#print axioms Li2Project.li2_hasSum
#print axioms Li2Project.li2_neg_one
#print axioms Li2Project.li2_deriv
#print axioms Li2Project.li2_deriv_zero
#print axioms Li2Project.li2_I_sub_negI
#print axioms Li2Project.catalan_pos

example : HasSum (fun j : ℕ => I ^ (j + 1) / ((j : ℂ) + 1) ^ 2)
    (-(piC ^ 2 / 48) + I * catalan) := by
  rw [← li2_I]
  exact li2_hasSum (by simp)

example : HasDerivAt li2 (log 2) (-1) := by
  simpa [show (1 : ℂ) + 1 = 2 by norm_num] using
    li2_deriv (z := -1) (by norm_num [OffCut]) (by norm_num)

#check @li2_remainder
#print axioms Li2Project.denominator_bound
#print axioms Li2Project.kernel_remainder
#print axioms Li2Project.li2_remainder
#print axioms Li2Project.li2_hasSum_integral

example : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    ‖li2 I - ∑ n ∈ Finset.range N, I^(n+1)/((n : ℂ)+1)^2‖ ≤ C / ((N : ℝ)+1)^2 :=
  li2_remainder (by simp [OffCut]) (by simp)

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    if (`OAI).isPrefixOf m || (`FourRows).isPrefixOf m then
      throwError "Unexpected dependency in the numerical computation {m}"
