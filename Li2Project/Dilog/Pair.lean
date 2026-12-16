module

public import Li2Project.Statements
import Li2Project.Orbit.Derivations
import Li2Project.Algebra.Exceptional
import Li2Project.Conditional.Motion

/-! T2 and the converse at every excluded rational input. -/

public section

namespace Li2Project
local notation "k" => algebraicClosure ℚ ℂ

theorem t2 : T2 :=
  t2_of_prime_action piC_transcendental prime_action

theorem t2_by_motion : T2 :=
  t2_of_motion piC_transcendental
    (fun p n => PrimeOrbit.move_preserves (prime_action p).choose_spec n)

theorem pi_li2_rat_iff (q : ℚ) :
    AlgebraicIndependent k (piPair (li2 q)) ↔ q ≠ 0 ∧ q ≠ 1 ∧ q ≠ -1 :=
  ⟨fun ha => ⟨fun h => (dependent_exceptional (.inl h)).1 ha,
    fun h => (dependent_exceptional (.inr (.inl h))).1 ha,
    fun h => (dependent_exceptional (.inr (.inr h))).1 ha⟩,
    fun h => (t2 q h.1 h.2.1 h.2.2).1⟩

theorem pi_upper_rat_iff (q : ℚ) :
    AlgebraicIndependent k (piPair (upper q)) ↔ q ≠ 0 ∧ q ≠ 1 ∧ q ≠ -1 :=
  ⟨fun ha => ⟨fun h => (dependent_exceptional (.inl h)).2 ha,
    fun h => (dependent_exceptional (.inr (.inl h))).2 ha,
    fun h => (dependent_exceptional (.inr (.inr h))).2 ha⟩,
    fun h => (t2 q h.1 h.2.1 h.2.2).2⟩

end Li2Project
