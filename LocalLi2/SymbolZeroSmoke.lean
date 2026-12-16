module

import Li2Project.Dilog.SymbolZero

open Li2Project IntermediateField

local notation "k" => algebraicClosure ℚ ℂ

#check @liSymbol_eq_zero_iff
#check @ratValue_transcendental_iff
#check @ratValue_mem_iff
#check @independent_single_rat_iff

-- No division by q or by 1-q is needed at the two endpoints.
example (b : Bool) (q : ℚ) :
    ratValue b q ∈ pairLogsField ↔ q = 0 ∨ q = 1 ∨ q = -1 ∨ q = 1/2 ∨ q = 2 :=
  ratValue_mem_iff piC_mem_pairLogsField log_two_mem_pairLogsField le_rfl b q

example : AlgebraicIndependent k (Sum.elim pairLogs fun _ : Unit => upper (5/3)) := by
  simpa [ratValue] using (independent_single_rat_iff true (5/3)).mpr (by norm_num)

example : AlgebraicIndependent k (Sum.elim pairLogs fun _ : Unit => li2 (-2)) := by
  simpa [ratValue] using (independent_single_rat_iff false (-2)).mpr (by norm_num)

example : ¬AlgebraicIndependent k (Sum.elim pairLogs fun _ : Unit => li2 (1/2)) := by
  have h := not_iff_not.mpr (independent_single_rat_iff false (1/2))
  simpa [ratValue] using h.mpr (by norm_num)

example : ¬AlgebraicIndependent k (Sum.elim pairLogs fun _ : Unit => upper 2) := by
  have h := not_iff_not.mpr (independent_single_rat_iff true 2)
  simpa [ratValue] using h.mpr (by norm_num)

example (b : Bool) : ratValue b 2 ∈ adjoin k ({piC, (Real.log 2 : ℂ)} : Set ℂ) :=
  ratValue_mem_of_symbol_zero (subset_adjoin _ _ (by simp)) (subset_adjoin _ _ (by simp))
    b ((liSymbol_eq_zero_iff 2).mpr (by simp))

#print axioms Li2Project.liSymbol_eq_zero_iff
#print axioms Li2Project.ratValue_transcendental_iff
#print axioms Li2Project.ratValue_mem_iff
#print axioms Li2Project.independent_single_rat_iff
