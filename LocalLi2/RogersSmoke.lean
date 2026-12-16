module

import Li2Project.Dilog.Rogers
import Li2Project.Arithmetic.Symmetries

open Li2Project

#check @ratValue_eq_normalized
#check @normalized_independent_iff
#check @symbol_zero_iff_relation
#check @ratValue_combination_mem_iff

example (q : ℚ) : IsAlgebraic ℚ (normalizedRogers q) ↔
    q = 0 ∨ q = 1 ∨ q = -1 ∨ q = 1/2 ∨ q = 2 := by
  rw [normalized_algebraic_iff, liSymbol_eq_zero_iff]

example (q : ℚ) (h : 1 < q) :
    upper q + logAbs q * (logAbs (1-q) / 2 - piC * Complex.I) =
      li2 q + logAbs q * (logAbs (1-q) / 2 + piC * Complex.I) := by
  simpa [logCorrection, ratValue, lipTerm, rogers, h, sub_eq_add_neg] using
    ratValue_add_correction true q

example : IsAlgebraic ℚ (normalizedRogers (-2) + normalizedRogers (2/3)) := by
  let q : Bool → ℚ := fun i => if i then -2 else 2/3
  have h := normalized_combination_iff q (Finsupp.single true 1 + Finsupp.single false 1)
  simp only [map_add, Finsupp.linearCombination_single, one_smul, Function.comp_apply,
    q, ↓reduceIte, Bool.false_eq_true] at h
  apply h.mpr
  rw [show (2/3 : ℚ) = -2/(-2-1) by norm_num, liSymbol_landen, add_neg_cancel]

example : upper (5/3) + li2 (3/5) ∈ logField := by
  let q : Bool → ℚ := fun i => if i then 5/3 else 3/5
  have h := ratValue_combination_mem_iff q id le_rfl logField_le_pairLogsField
    (Finsupp.single true 1 + Finsupp.single false 1)
  simp only [map_add, Finsupp.linearCombination_single, one_smul, Function.comp_apply,
    q, id, ↓reduceIte, Bool.false_eq_true, ratValue, Rat.cast_div, Rat.cast_ofNat] at h
  apply h.mpr
  rw [show (3/5 : ℚ) = (5/3 : ℚ)⁻¹ by norm_num, liSymbol_inv, add_neg_cancel]

#print axioms Li2Project.ratValue_add_correction
#print axioms Li2Project.normalized_functional
#print axioms Li2Project.normalized_independent_iff
#print axioms Li2Project.normalized_combination_iff
#print axioms Li2Project.symbol_zero_iff_relation
#print axioms Li2Project.ratValue_combination_mem_iff
