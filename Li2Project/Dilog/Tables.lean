module

public import Li2Project.Dilog.Height
public import Li2Project.Rank.Table
import Li2Project.Algebra.Base

/-! Absolute transcendence degrees, with only the dilogarithms as
generators. The difference between the two tables occurs at N = 4. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence IntermediateField Set Li2Project.Height

variable (N : ℕ)

namespace FractionsThrough

theorem covers : Covers N (range (values N)) := by
  intro p hp hn a ha hl
  let x : FractionsThrough N :=
    ⟨⟨⟨p,hp⟩,mem_primesThrough.mpr hn⟩, ⟨a,hl⟩, ha⟩
  refine ⟨x,?_⟩
  rw [values, arg, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  rfl

theorem trdeg_with_pi :
    Algebra.trdeg qbar (adjoin qbar (insert piC (range (values N)))) =
      (↑(1 + Height.count N) : Cardinal) := by
  rw [(covers N).trdeg_insert, ← Set.Sum.elim_range, total_trdeg, Fintype.card_empty,
    Nat.zero_add, Nat.add_assoc, Height.count]

private theorem card_small (hN : N < 5) : Fintype.card (FractionsThrough N) = Height.count N := by
  rw [FractionsThrough.card, Finset.sum_filter]
  interval_cases N <;> rfl

private theorem derivative_pi (hN : 5 ≤ N) (D : CDer)
    (h : ∀ y ∈ range (values N), D y = 0) : D piC = 0 :=
  (covers N).fixes_pi hN base_independent h

theorem pi_algebraic_iff :
    IsAlgebraic (adjoin qbar (range (values N))) piC ↔ 5 ≤ N := by
  refine ⟨fun h => le_of_not_gt fun hN => small_pi (trdeg_with_pi N) (card_small N hN) h,
    fun hN => algebraic_of_fixed (derivative_pi N hN)⟩

theorem absolute_trdeg :
    Algebra.trdeg qbar (adjoin qbar (range (values N))) =
      (↑((if 5 ≤ N then 1 else 0) + Height.count N) : Cardinal) := by
  split
  · rename_i hN
    exact (trdeg_remove_pi (derivative_pi N hN)).trans (trdeg_with_pi N)
  · rename_i hN
    rw [Nat.zero_add]
    exact small_trdeg (trdeg_with_pi N) (card_small N (lt_of_not_ge hN))

end FractionsThrough

namespace ProperFractions

theorem value_mem {n a : ℕ} (hn : n ≤ N) (ha : 0 < a) (hl : a < n) :
    fracValue a n ∈ range (values N) := by
  let x : ProperFractions N := ⟨⟨n,Nat.lt_succ_of_le hn⟩,⟨a,hl⟩,ha⟩
  refine ⟨x,?_⟩
  rw [values, arg, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  rfl

theorem covers : Covers N (range (values N)) :=
  fun _ _ hn _ ha hl => value_mem N hn ha hl

theorem trdeg_with_pi :
    Algebra.trdeg qbar (adjoin qbar (insert piC (range (values N)))) =
      (↑(1 + Height.count N) : Cardinal) := by
  rw [(covers N).trdeg_insert, ← Set.Sum.elim_range, total_trdeg, Fintype.card_empty,
    Nat.zero_add, Nat.add_assoc, Height.count]

private theorem card_small (hN : N < 4) : Fintype.card (ProperFractions N) = Height.count N := by
  rw [ProperFractions.card]
  interval_cases N <;> rfl

private theorem derivative_pi (hN : 4 ≤ N) (D : CDer)
    (h : ∀ y ∈ range (values N), D y = 0) : D piC = 0 :=
  fixes_pi_of_thirds_quarters h
    (value_mem N (by omega) (by decide) (by decide))
    (value_mem N (by omega) (by decide) (by decide))
    (value_mem N hN (by decide) (by decide))
    (value_mem N hN (by decide) (by decide))

theorem pi_algebraic_iff :
    IsAlgebraic (adjoin qbar (range (values N))) piC ↔ 4 ≤ N := by
  refine ⟨fun h => le_of_not_gt fun hN => small_pi (trdeg_with_pi N) (card_small N hN) h,
    fun hN => algebraic_of_fixed (derivative_pi N hN)⟩

theorem absolute_trdeg :
    Algebra.trdeg qbar (adjoin qbar (range (values N))) =
      (↑((if 4 ≤ N then 1 else 0) + Height.count N) : Cardinal) := by
  split
  · rename_i hN
    exact (trdeg_remove_pi (derivative_pi N hN)).trans (trdeg_with_pi N)
  · rename_i hN
    rw [Nat.zero_add]
    exact small_trdeg (trdeg_with_pi N) (card_small N (lt_of_not_ge hN))

end ProperFractions

theorem trdeg_tables_eq_iff :
    Algebra.trdeg qbar (adjoin qbar (range (FractionsThrough.values N))) =
      Algebra.trdeg qbar (adjoin qbar (range (ProperFractions.values N))) ↔ N ≠ 4 := by
  rw [FractionsThrough.absolute_trdeg, ProperFractions.absolute_trdeg, Nat.cast_inj]
  split_ifs <;> omega

end Li2Project
