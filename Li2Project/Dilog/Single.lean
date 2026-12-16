module

public import Li2Project.Statements
import Li2Project.Orbit.Realization
import Li2Project.Conditional.Scaling

/-! T1, including the point 1 and the two boundary values. -/

public section

namespace Li2Project

theorem t1 : T1 :=
  t1_of_weightAction weight_realization.choose_spec

theorem t1_by_scaling : T1 :=
  t1_of_scaling (scaling_realization 2)

theorem li2_algebraic_iff {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (li2 z) ↔ z = 0 :=
  ⟨fun ha => Classical.byContradiction fun hn => (t1 z hz hn).1 ha,
    by rintro rfl; rw [li2_zero]; exact isAlgebraic_zero⟩

theorem upper_algebraic_iff {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (upper z) ↔ z = 0 :=
  ⟨fun ha => Classical.byContradiction fun hn => (t1 z hz hn).2 ha,
    by rintro rfl; rw [upper_zero]; exact isAlgebraic_zero⟩

theorem t1_iff : T1Iff := fun _ hz =>
  ⟨not_congr (li2_algebraic_iff hz), not_congr (upper_algebraic_iff hz)⟩

theorem li2_rat_transcendental_iff (q : ℚ) :
    Transcendental ℚ (li2 q) ↔ q ≠ 0 := by
  change ¬IsAlgebraic ℚ (li2 q) ↔ _
  rw [li2_algebraic_iff (isAlgebraic_ratCast ℚ q),Rat.cast_eq_zero]

theorem upper_rat_transcendental_iff (q : ℚ) :
    Transcendental ℚ (upper q) ↔ q ≠ 0 := by
  change ¬IsAlgebraic ℚ (upper q) ↔ _
  rw [upper_algebraic_iff (isAlgebraic_ratCast ℚ q),Rat.cast_eq_zero]

end Li2Project
