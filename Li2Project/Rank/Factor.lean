module

public import Li2Project.Rank.UnitInterval
public import Li2Project.Conditional.Symbol
import Li2Project.Rank.Reduction

/-! The same linear map handles all rational arguments, on both lips. -/

public section

namespace Li2Project.Rank
open OAI.NumberTheory.Transcendence

theorem rational_functional {D : CDer} (h : Fixes D) :
    ∃ L : SymbolSpace →ₗ[ℚ] ℂ, ∀ (b : Bool) (q : ℚ), D (ratValue b q) = L (liSymbol q) := by
  obtain ⟨L, e⟩ := interval_functional h
  exact ⟨L, h.reduce e⟩

theorem equal_symbols {D : CDer} (h : Fixes D)
    {q r : ℚ} (e : liSymbol q = liSymbol r) (b c : Bool) :
    D (ratValue b q) = D (ratValue c r) := by
  obtain ⟨_,f⟩ := rational_functional h
  rw [f, f, e]

end Li2Project.Rank
