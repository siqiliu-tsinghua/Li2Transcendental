module

import Li2Project.Dilog.Gradient

open Li2Project OAI.NumberTheory.Transcendence

#check @pi_with_ratValues_iff
#check @gradient_trdeg
#check @absolute_ratValues_trdeg
#check @gradient_algebraic_iff

private def q (b : Bool) : ℚ := if b then 2 else 1

private theorem v1 : gradient false 1 = 0 := by
  have h : liSymbol 1 = 0 := (liSymbol_eq_zero_iff _).mpr (.inr (.inl rfl))
  funext i
  cases i <;> simp [gradient,vp,h]

-- The two values are independent by themselves. The prime row detects
-- the second value and the weight row then detects the first.
example : AlgebraicIndependent qbar (fun i => ratValue false (q i)) := by
  apply (absolute_independent_iff q (fun _ => false)).mpr
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [Fintype.sum_bool] at hc
  have h2 := congrFun hc (some (.inl twoPrime))
  change c true * gradient false 2 (.inl twoPrime) +
    c false * gradient false 1 (.inl twoPrime) = 0 at h2
  have hv : vp twoPrime 2 = 1 := by decide +kernel
  have hl : logB (2 : ℂ) ≠ 0 := logB_ne_zero (by norm_num) (by norm_num)
  rw [v1, Pi.zero_apply, mul_zero, add_zero] at h2
  have ht : c true = 0 := by simpa [gradient,slopeRat,hv,hl] using h2
  have h1 := congrFun hc none
  change c true * ratValue false 2 + c false * ratValue false 1 = 0 at h1
  have hne : ratValue false 1 ≠ 0 := li2_ne_zero (by norm_num : ((1 : ℚ) : ℂ) ≠ 0)
  rw [ht,zero_mul,zero_add] at h1
  rintro (_ | _)
  · exact (mul_eq_zero.mp h1).resolve_right hne
  · exact ht

-- Adjoining π makes the first value algebraic.
example : ¬ AlgebraicIndependent piField (fun i => ratValue false (q i)) :=
  fun h => ((gradient_independent_iff q (fun _ => false) le_rfl
    piField_le_zetaConstants).mp h).ne_zero false v1

#print axioms Li2Project.gradient_family
#print axioms Li2Project.gradient_trdeg
#print axioms Li2Project.pi_with_ratValues_iff
#print axioms Li2Project.absolute_independent_iff
#print axioms Li2Project.absolute_ratValues_trdeg
#print axioms Li2Project.gradient_algebraic_iff
