module

public import Li2Project.Statements
import Li2Project.Dilog.Multiplicative
import Li2Project.Dilog.Roots
import Li2Project.Algebra.Exceptional

/-! T2 with the whole algebraic closure as parameter space.
Both boundary choices have exactly the same three exceptions. -/

public noncomputable section

namespace Li2Project
local notation "k" => algebraicClosure ℚ ℂ

variable {z : ℂ}

theorem t2_algebraic (ha : IsAlgebraic ℚ z) (h0 : z ≠ 0) (h1 : z ≠ 1) (hm : z ≠ -1) :
    AlgebraicIndependent k (piPair (li2 z)) ∧
      AlgebraicIndependent k (piPair (upper z)) := by
  by_cases h : IsOfFinOrder z
  · exact pi_li2_root h h1 hm
  · exact ⟨pi_li2_of_infinite_order ha h0 h false, pi_li2_of_infinite_order ha h0 h true⟩

private theorem exceptional (h : z = 0 ∨ z = 1 ∨ z = -1) :
    ¬AlgebraicIndependent k (piPair (li2 z)) ∧
      ¬AlgebraicIndependent k (piPair (upper z)) := by
  rcases h with rfl | rfl | rfl
  · simpa only [Rat.cast_zero] using dependent_exceptional (q := 0) (.inl rfl)
  · simpa only [Rat.cast_one] using dependent_exceptional (q := 1) (.inr (.inl rfl))
  · simpa only [Rat.cast_neg,Rat.cast_one] using dependent_exceptional (q := -1) (.inr (.inr rfl))

theorem pi_li2_algebraic_iff (ha : IsAlgebraic ℚ z) :
    AlgebraicIndependent k (piPair (li2 z)) ↔ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 :=
  ⟨fun h => ⟨fun e => (exceptional (.inl e)).1 h,
    fun e => (exceptional (.inr (.inl e))).1 h, fun e => (exceptional (.inr (.inr e))).1 h⟩,
    fun h => (t2_algebraic ha h.1 h.2.1 h.2.2).1⟩

theorem pi_upper_algebraic_iff (ha : IsAlgebraic ℚ z) :
    AlgebraicIndependent k (piPair (upper z)) ↔ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 :=
  ⟨fun h => ⟨fun e => (exceptional (.inl e)).2 h,
    fun e => (exceptional (.inr (.inl e))).2 h, fun e => (exceptional (.inr (.inr e))).2 h⟩,
    fun h => (t2_algebraic ha h.1 h.2.1 h.2.2).2⟩

theorem t2_iff : T2Iff := fun _ ha =>
  ⟨pi_li2_algebraic_iff ha, pi_upper_algebraic_iff ha⟩

end Li2Project
