module

import Li2Project.Catalan.PathComparison
import Li2Project.Catalan.KummerParity
open Li2Project Li2Project.Symmetric Li2Project.Magnus
open OAI.NumberTheory.Transcendence Curves

#check @bettiChart
#check @map_bettiChart_pro
#check @PB_spec
#print axioms Li2Project.Symmetric.betti_positive
#print axioms Li2Project.Symmetric.bettiChart
#print axioms Li2Project.Symmetric.map_bettiChart_pro
#print axioms Li2Project.Symmetric.PB_spec
#print axioms Li2Project.Symmetric.comparison_delta
#print axioms Li2Project.Symmetric.comparison_pure

variable [FreeLine]
example (v : M ℤ) : Series.map (Int.castRingHom ℤ_[2]) (bettiChart ℤ v) =
    positiveBasis.proBetti ℤ_[2] 2 (.of (gamma false)) *
      Series.subst (fun i => positiveBasis.proBetti ℤ_[2] 2 (.of (loop i)) - 1)
        (by simp) (Series.map (Int.castRingHom ℤ_[2]) v) := map_bettiChart_pro ℤ_[2] v

example : -(comparison (Δ ℂ) [false,true]) = 4 * Complex.I * catalan := by
  rw [comparison_delta, delta_AB]

example : comparison (skew ℂ) = tatePeriod ^ 2 • skew ℂ := by
  exact comparison_pure (by simpa using skew_mem (1 : ℂ))
