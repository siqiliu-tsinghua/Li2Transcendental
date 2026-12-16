module

public import Li2Project.Rank.Fixes
public import Li2Project.Arithmetic.Wedge
import Li2Project.Rank.Functional
import Li2Project.Rank.Law
import Li2Project.Bridge.Curves

/-! The derivative of every rational dilogarithm in the open interval
factors through its symbol, simultaneously for all the arguments. -/

public section

namespace Li2Project.Rank
open OAI.NumberTheory.Transcendence Curves

attribute [local instance] Bridge.freeLine

theorem interval_functional {D : CDer} (h : Fixes D) :
    ∃ L : SymbolSpace →ₗ[ℚ] ℂ, ∀ q ∈ Set.Ioo (0 : ℚ) 1, D (li2 (q : ℂ)) = L (liSymbol q) := by
  obtain ⟨J, d, Φ, law⟩ := rational_path_law D
  exact (equations d h law).functional h

end Li2Project.Rank
