module

import Li2Project.Dilog.Symbol

open Li2Project

#check @independent_of_symbols
#check @independent_of_symbol_det
#check @independent_symbol_subfamily
#check @independent_combinations_of_symbols

private def three : Nat.Primes := ⟨3, by decide⟩
private def five : Nat.Primes := ⟨5, by decide⟩

private def q : Fin 3 → ℚ := ![-2, 5/3, 5]
private def rows : Fin 3 → PrimePair := ![(twoPrime,three),(twoPrime,five),(three,five)]
private def above : Fin 3 → Bool := ![false, true, false]

private theorem minor_eq :
    symbolMatrix q rows = !![1, 0, 0; 1, -1, 1; 0, -2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem certificate : (symbolMatrix q rows).det = 2 := by
  rw [minor_eq, Matrix.det_fin_three]
  norm_num

-- Each input may use its own boundary choice.
example : AlgebraicIndependent (algebraicClosure ℚ ℂ) (Sum.elim pairLogs
    ![li2 (-2), upper (5/3), li2 5]) := by
  have h := independent_of_symbol_det q above rows (by rw [certificate]; norm_num)
  have e : (fun i => ratValue (above i) (q i)) = ![li2 (-2), upper (5/3), li2 5] := by
    funext i
    fin_cases i <;> norm_num [ratValue, above, q]
  rw [e] at h
  exact h

example : symbolRank q = 3 := by
  have h := liSymbol_independent_of_det (q := q) rows (by rw [certificate]; norm_num)
  rw [symbolRank, finrank_span_eq_card h, Fintype.card_fin]

-- The half argument has zero symbol and is deliberately excluded from T3.
example : liSymbol (1/2) = 0 := by
  ext u
  rw [liSymbol, commCoeff, show (1 : ℚ) - 1/2 = 1/2 by norm_num, mul_comm, sub_self,
    Int.cast_zero]
  rfl

#print axioms Li2Project.independent_of_symbols
#print axioms Li2Project.independent_of_symbol_det
#print axioms Li2Project.independent_symbol_subfamily
#print axioms Li2Project.independent_combinations_of_symbols
