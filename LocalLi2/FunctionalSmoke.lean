module

import Li2Project.Rank.UnitInterval
import Li2Project.Rank.Functional

open Li2Project Li2Project.Rank
open OAI.NumberTheory.Transcendence

#check @velocity_row
#check @observed_interval
#check @Equations.alternating
#check @interval_functional

example (D : CDer) (hπ : D piC = 0) (hl : ∀ p : Nat.Primes, D (Real.log p.val : ℂ) = 0) :
    ∃ L : (PrimePair → ℚ) →ₗ[ℚ] ℂ,
      ∀ q : ℚ, 0 < q → q < 1 → D (li2 q) =
        L (fun u => (commCoeff u.1 u.2 q : ℚ)) := by
  have h : Fixes D := by
    rintro (_ | p)
    · exact hπ
    · exact hl p
  obtain ⟨L, e⟩ := interval_functional h
  exact ⟨L, fun q h₀ h₁ => e q ⟨h₀,h₁⟩⟩

example (D : CDer) (h : Fixes D) : D (li2 (1/2)) = 0 := by
  obtain ⟨L,e⟩ := interval_functional h
  have hh := e (1/2) (by constructor <;> norm_num)
  have hs : liSymbol (1/2) = 0 := by
    rw [liSymbol_eq_wedge, show (1:ℚ) - 1/2 = 1/2 by norm_num, vWedge_same]
  rw [hs, map_zero] at hh
  simpa using hh

#print axioms Li2Project.Rank.velocity_row
#print axioms Li2Project.Rank.Equations.alternating
#print axioms Li2Project.Rank.Equations.functional
#print axioms Li2Project.Rank.interval_functional
