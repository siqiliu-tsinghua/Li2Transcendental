module

public import Li2Project.Analysis.LogValuation
public import OAI.NumberTheory.Transcendence.Shared.CDer
import Li2Project.Orbit.PrimeAction

/-! A derivation fixing π and all prime logarithms fixes the logarithm of every rational. -/

@[expose] public noncomputable section

namespace Li2Project.Rank
open OAI.NumberTheory.Transcendence

abbrev lp (s : ℚ) := Complex.log (s : ℂ)

def Fixes (D : CDer) : Prop := ∀ i, D (base i) = 0

variable {D : CDer}

theorem Fixes.pi (h : Fixes D) : D piC = 0 := h none

theorem Fixes.log (h : Fixes D) (q : ℚ) : D (lp q) = 0 := by
  by_cases hq : q = 0
  · simp [lp, hq]
  rw [lp, complex_log_rat_sum hq (Finset.Subset.refl _), map_add, map_sum]
  split <;> simp [h _, D.leibniz, h.pi, deriv_I, D.map_intCast]

end Li2Project.Rank
