module

import Li2Project.Conditional.Motion
import Li2Project.Analysis.LogValuation

open Li2Project Li2Project.PrimeOrbit OAI.NumberTheory.Transcendence

#print axioms Li2Project.complex_log_rat_sum

private def p3 : Nat.Primes := ⟨3,by decide⟩
private def third : Point := ⟨1/3, by norm_num, by norm_num⟩

example : values (.A third) = -base (some p3) ∧
    values (.B third) = base (some p3) - base (some twoPrime) := by
  constructor
  · rw [values,log_rat_branch]
    rw [ite_eq_right (show ¬third.val < 0 by norm_num [third]), add_zero]
    change (↑(Real.log (third.val : ℝ)) : ℂ) = -↑(Real.log ((3 : ℕ) : ℝ))
    rw [show (third.val : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num [third,one_div],
      Real.log_inv, Complex.ofReal_neg]
  · rw [values,logB,← Rat.cast_one (α := ℂ),← Rat.cast_sub,log_rat_branch]
    rw [ite_eq_right (show ¬1-third.val < 0 by norm_num [third]), add_zero]
    change -(↑(Real.log ((1-third.val : ℚ) : ℝ)) : ℂ) =
      ↑(Real.log ((3 : ℕ) : ℝ)) - ↑(Real.log ((2 : ℕ) : ℝ))
    rw [show ((1-third.val : ℚ) : ℝ) = ((2 : ℕ) : ℝ)/((3 : ℕ) : ℝ) by norm_num [third],
      Real.log_div (by norm_num) (by norm_num), Complex.ofReal_sub,neg_sub]

example (x : Coord → ℂ) :
    let y := word (bracket twoPrime p3 1 1) x
    y .tate = x .tate ∧ y (.prime twoPrime) = x (.prime twoPrime) ∧
    y (.prime p3) = x (.prime p3) ∧ y (.A third) = x (.A third) ∧
    y (.B third) = x (.B third) ∧ y (.L third) = x (.L third) + 1 := by
  dsimp only
  rw [commutator_word]
  simp [central,show commCoeff twoPrime p3 third.val = 1 by decide +kernel]

example (hπ : Transcendental qbar piC) (hb : AlgebraicIndependent qbar base)
    (act : ∀ p, ∃ D, PrimeAction p D) : T2 ∧ T3 :=
  ⟨t2_of_motion hπ (fun p _ => move_preserves (act p).choose_spec _),
    t3_of_translation hb (translate_preserves act)⟩

#check @word_stable
#check @diagonal_word
#print axioms Li2Project.PrimeOrbit.move_block
#print axioms Li2Project.PrimeOrbit.move_log
#print axioms Li2Project.PrimeOrbit.move_inverse
#print axioms Li2Project.PrimeOrbit.move_iterate
#print axioms Li2Project.PrimeOrbit.word_stable
#print axioms Li2Project.PrimeOrbit.commutator_word
#print axioms Li2Project.PrimeOrbit.translate_preserves
#print axioms Li2Project.t2_of_motion
#print axioms Li2Project.t3_of_translation
