module

public import Li2Project.Dilog.Rank
public import Li2Project.Rank.Height
import Li2Project.Orbit.Derivations

/-! Exact ranks over finite ground fields. The two tables below have
different sizes but attain the same transcendence degree at every N. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence IntermediateField Set

/-- Primes dividing q suffice, even if 1-q has other prime factors. -/
theorem supported_symbol_family {ι : Type*} (q : ι → ℚ) (b : ι → Bool)
    {B : IntermediateField qbar ℂ} (hπ : piC ∈ B)
    (hs : ∀ i p, vp p (q i) ≠ 0 → base (some p) ∈ B) :
    SymbolFamily (fun i => ratValue (b i) (q i)) (liSymbol ∘ q) B :=
  (rational_symbol_family q b).of_support prime_action hπ hs

variable (N : ℕ) (U : Type)

namespace FractionsThrough

def values (x : FractionsThrough N) : ℂ := li2 x.arg

theorem bounded_family :
    SymbolFamily (values N) (liSymbol ∘ arg) (Height.field N U) :=
  supported_symbol_family arg (fun _ => false) (Height.pi_mem N U)
    (fun x _ h => Height.log_mem N U ((vp_fraction_le x.pos x.lt h).trans x.le))

theorem relative_trdeg :
    Algebra.trdeg (Height.field N U) (adjoin (Height.field N U) (range (values N))) =
      (↑((Nat.primeCounting N).choose 2) : Cardinal) := by
  rw [← rank]
  exact Height.relative (bounded_family N U)

theorem total_trdeg [Subsingleton U] [Fintype U] :
    Algebra.trdeg qbar (adjoin qbar (range (Sum.elim (Height.ground N U) (values N)))) =
      (↑(Fintype.card U + 1 + Nat.primeCounting N + (Nat.primeCounting N).choose 2) :
        Cardinal) := by
  rw [← rank]
  exact Height.total (bounded_family N U) pairLogs_independent

end FractionsThrough

namespace ProperFractions

def values (x : ProperFractions N) : ℂ := li2 x.arg

theorem bounded_family :
    SymbolFamily (values N) (liSymbol ∘ arg) (Height.field N U) :=
  supported_symbol_family arg (fun _ => false) (Height.pi_mem N U)
    (fun x _ h => Height.log_mem N U ((vp_fraction_le x.pos x.lt h).trans x.le))

theorem relative_trdeg :
    Algebra.trdeg (Height.field N U) (adjoin (Height.field N U) (range (values N))) =
      (↑((Nat.primeCounting N).choose 2) : Cardinal) := by
  rw [← rank]
  exact Height.relative (bounded_family N U)

theorem total_trdeg [Subsingleton U] [Fintype U] :
    Algebra.trdeg qbar (adjoin qbar (range (Sum.elim (Height.ground N U) (values N)))) =
      (↑(Fintype.card U + 1 + Nat.primeCounting N + (Nat.primeCounting N).choose 2) :
        Cardinal) := by
  rw [← rank]
  exact Height.total (bounded_family N U) pairLogs_independent

end ProperFractions

end Li2Project
