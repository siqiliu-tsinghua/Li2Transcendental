module

public import Li2Project.Rank.Total
public import Li2Project.Rank.Support
public import Li2Project.Arithmetic.Height

/-! A finite ground family for bounded denominators. Take U = Empty to
include only π and the relevant logarithms, or U = Unit to add G. -/

@[expose] public noncomputable section

namespace Li2Project.Height
open OAI.NumberTheory.Transcendence IntermediateField Set

variable (N : ℕ) (U : Type)

abbrev Ground := Option U ⊕ ↥(primesThrough N)

def index : Ground N U → Option Unit ⊕ Nat.Primes :=
  Sum.map (Option.map (fun _ => ())) Subtype.val

def ground : Ground N U → ℂ := pairLogs ∘ index N U

def field : IntermediateField qbar ℂ := adjoin qbar (range (ground N U))

theorem pi_mem : piC ∈ field N U := subset_adjoin _ _ ⟨.inl none, rfl⟩

theorem log_mem {p : Nat.Primes} (hp : p.val ≤ N) : base (some p) ∈ field N U :=
  subset_adjoin _ _ ⟨.inr ⟨p,mem_primesThrough.mpr hp⟩, rfl⟩

theorem le_pair : field N U ≤ adjoin qbar (range pairLogs) :=
  adjoin.mono _ _ _ (range_comp_subset_range _ _)

theorem ground_independent [Subsingleton U] (h : AlgebraicIndependent qbar pairLogs) :
    AlgebraicIndependent qbar (ground N U) := by
  apply h.comp
  refine Function.Injective.sumMap ?_ Subtype.val_injective
  rintro (_ | i) (_ | j) e
  · rfl
  · contradiction
  · contradiction
  · rw [Subsingleton.elim i j]

theorem card_ground [Fintype U] :
    Fintype.card (Ground N U) = Fintype.card U + 1 + Nat.primeCounting N := by
  rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe, card_primesThrough]

variable {N U} {ι : Type*} [Finite ι] {q : ι → ℚ}
  (a : SymbolFamily (fun i => li2 (q i)) (liSymbol ∘ q) (field N U))

include a

theorem relative :
    Algebra.trdeg (field N U) (adjoin (field N U) (range fun i => li2 (q i))) =
      (symbolRank q : Cardinal) :=
  a.trdeg_eq_finrank le_rfl (le_pair N U)

theorem total [Subsingleton U] [Fintype U] (h : AlgebraicIndependent qbar pairLogs) :
    Algebra.trdeg qbar (adjoin qbar (range
      (Sum.elim (ground N U) (fun i => li2 (q i))))) =
      (↑(Fintype.card U + 1 + Nat.primeCounting N + symbolRank q) : Cardinal) := by
  rw [a.total_finite (ground_independent N U h) (le_pair N U), card_ground]
  rfl

end Li2Project.Height
