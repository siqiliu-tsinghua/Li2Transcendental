module

public import OAI.NumberTheory.Transcendence.Shared.CDer
public import Mathlib.Tactic.LinearCombination

/-! A two-column independence test, including relative base fields. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence

theorem independent_bool_of_det {K : IntermediateField qbar ℂ} {x : Bool → ℂ}
    {D E : CDer} (hd : K ≤ D.constField) (he : K ≤ E.constField)
    (hne : D (x false) * E (x true) - D (x true) * E (x false) ≠ 0) :
    AlgebraicIndependent K x := by
  let d (b : Bool) := if b then E else D
  apply CDer.algebraicIndependent_of_linearIndependent (dd := d)
  · rintro (_ | _)
    · exact hd
    · exact he
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [Fintype.sum_bool] at hc
  have h0 : c true * D (x true) + c false * D (x false) = 0 := congrFun hc false
  have h1 : c true * E (x true) + c false * E (x false) = 0 := congrFun hc true
  rintro (_ | _)
  · apply mul_right_cancel₀ hne
    rw [zero_mul]
    linear_combination E (x true) * h0 - D (x true) * h1
  · apply mul_right_cancel₀ hne
    rw [zero_mul]
    linear_combination D (x false) * h1 - E (x false) * h0

end Li2Project
