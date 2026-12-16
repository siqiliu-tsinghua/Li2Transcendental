module

public import Li2Project.Rank.Height
public import Li2Project.Rank.Fifths
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-! Removing fixed quantities from a list of field generators. -/

@[expose] public noncomputable section

namespace Li2Project.Height
open OAI.NumberTheory.Transcendence IntermediateField Set

variable {N : ℕ} {s t : Set ℂ} {z : ℂ}

theorem algebraic_of_fixed (h : ∀ D : CDer, (∀ y ∈ s, D y = 0) → D z = 0) :
    IsAlgebraic (adjoin qbar s) z := by
  apply FieldDerivation.isAlgebraic_iff_deriv_zero.mpr
  intro D
  exact h (D.restrictScalars ℚ) fun y hy =>
    D.map_algebraMap ⟨y,subset_adjoin qbar s hy⟩

theorem trdeg_of_fixed (hle : s ⊆ t)
    (h : ∀ D : CDer, (∀ y ∈ s, D y = 0) → ∀ z ∈ t, D z = 0) :
    Algebra.trdeg qbar (adjoin qbar s) = Algebra.trdeg qbar (adjoin qbar t) := by
  have e : Fields.dSpan qbar s = Fields.dSpan qbar t := by
    refine le_antisymm (Fields.dSpan_mono hle) (Fields.dSpan_le_iff.mpr ?_)
    intro x hx
    rw [SetLike.mem_coe, mem_acl]
    exact algebraic_of_fixed (fun D hD => h D hD x hx)
  rw [← Fields.rank_dSpan, ← Fields.rank_dSpan, e]

theorem Covers.trdeg_insert (hs : Covers N s) :
    Algebra.trdeg qbar (adjoin qbar (insert piC s)) =
      Algebra.trdeg qbar (adjoin qbar (range (ground N Empty) ∪ s)) := by
  apply trdeg_of_fixed
  · exact insert_subset (Or.inl ⟨.inl none,rfl⟩) subset_union_right
  intro D h z hz
  have hπ := h _ (mem_insert _ _)
  have hf : ∀ y ∈ s, D y = 0 := fun y hy => h y (mem_insert_of_mem _ hy)
  rcases hz with ⟨(a | p), rfl⟩ | hz
  · cases a with
    | none => exact hπ
    | some u => exact isEmptyElim u
  · exact hs.fixes_log hf hπ p.val.property (mem_primesThrough.mp p.property)
  · exact hf z hz

theorem trdeg_remove_pi (hπ : ∀ D : CDer, (∀ y ∈ s, D y = 0) → D piC = 0) :
    Algebra.trdeg qbar (adjoin qbar s) =
      Algebra.trdeg qbar (adjoin qbar (insert piC s)) := by
  apply trdeg_of_fixed (subset_insert _ _)
  intro D h z hz
  rcases hz with rfl | hz
  · exact hπ D h
  · exact h _ hz

def count (N : ℕ) : ℕ := Nat.primeCounting N + (Nat.primeCounting N).choose 2

def withPi {ι : Type} (x : ι → ℂ) (i : Option ι) := i.elim piC x

theorem range_withPi {ι : Type} (x : ι → ℂ) : range (withPi x) = insert piC (range x) := by
  ext z
  constructor
  · rintro ⟨(_ | i),rfl⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_range_self i)
  · rintro (rfl | ⟨i,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some i,rfl⟩

theorem small_independent {ι : Type} [Fintype ι] {x : ι → ℂ}
    (h : Algebra.trdeg qbar (adjoin qbar (insert piC (range x))) = (↑(1 + count N) : Cardinal))
    (hc : Fintype.card ι = count N) : AlgebraicIndependent qbar (withPi x) := by
  apply ai_of_le_trdeg
  rw [range_withPi, h, Cardinal.mk_fintype, Fintype.card_option, hc, Nat.add_comm]

theorem small_trdeg {ι : Type} [Fintype ι] {x : ι → ℂ}
    (h : Algebra.trdeg qbar (adjoin qbar (insert piC (range x))) = (↑(1 + count N) : Cardinal))
    (hc : Fintype.card ι = count N) :
    Algebra.trdeg qbar (adjoin qbar (range x)) = (count N : Cardinal) := by
  have hi : AlgebraicIndependent qbar x :=
    (small_independent h hc).comp some (Option.some_injective _)
  rw [trdeg_adjoin_of_ai hi, Cardinal.mk_fintype, hc]

theorem small_pi {ι : Type} [Fintype ι] {x : ι → ℂ}
    (h : Algebra.trdeg qbar (adjoin qbar (insert piC (range x))) = (↑(1 + count N) : Cardinal))
    (hc : Fintype.card ι = count N) :
    Transcendental (adjoin qbar (range x)) piC := by
  have hi := small_independent h hc
  have e := hi.transcendental_adjoin (s := range some) (i := none) (by simp)
  rw [← range_comp] at e
  exact IntermediateField.transcendental_adjoin_iff.mpr e

end Li2Project.Height
