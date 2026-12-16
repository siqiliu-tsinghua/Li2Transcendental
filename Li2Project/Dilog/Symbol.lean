module

public import Li2Project.Arithmetic.Symbol
public import Li2Project.Dilog.Joint
import Li2Project.Conditional.Symbol
import Li2Project.Orbit.Derivations

/-!
A rank lower bound for any family of rational dilogarithms over π,
Catalan's constant and all prime logarithms. No converse about arbitrary
dependencies is needed for the bound.
-/

public noncomputable section

namespace Li2Project

local notation "k" => algebraicClosure ℚ ℂ
variable {ι κ : Type*} (q : ι → ℚ) (above : ι → Bool)

/-- Independent symbols suffice, also for an infinite indexed family. -/
theorem independent_of_symbols (h : LinearIndependent ℚ (liSymbol ∘ q)) :
    AlgebraicIndependent k (Sum.elim pairLogs fun i => ratValue (above i) (q i)) :=
  independent_of_velocity_symbols pairLogs_independent prime_velocity q above h

/-- A nonzero rational minor is a checkable certificate. -/
theorem independent_of_symbol_det [Fintype ι] [DecidableEq ι] (rows : ι → PrimePair)
    (h : (symbolMatrix q rows).det ≠ 0) :
    AlgebraicIndependent k (Sum.elim pairLogs fun i => ratValue (above i) (q i)) :=
  independent_of_symbols q above (liSymbol_independent_of_det rows h)

/-- A lower bound witnessed by a subfamily of the input, with its original indices. -/
theorem independent_symbol_subfamily [Finite ι] :
    ∃ f : Fin (symbolRank q) ↪ ι, AlgebraicIndependent k
      (Sum.elim pairLogs fun j => ratValue (above (f j)) (q (f j))) := by
  obtain ⟨f, h, _⟩ := exists_liSymbol_basis q
  exact ⟨f, independent_of_symbols (q ∘ f) (above ∘ f) h⟩

/-- The same criterion for rational combinations with finite support per entry. -/
theorem independent_combinations_of_symbols (a : κ → ι →₀ ℚ)
    (h : LinearIndependent ℚ (fun j => Finsupp.linearCombination ℚ (liSymbol ∘ q) (a j))) :
    AlgebraicIndependent k (Sum.elim pairLogs fun j =>
      Finsupp.linearCombination ℚ (fun i => ratValue (above i) (q i)) (a j)) :=
  combinations_of_velocity_symbols pairLogs_independent prime_velocity q above a h

end Li2Project
