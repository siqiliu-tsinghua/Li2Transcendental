module

import Li2Project.Statements
import OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods

open OAI.NumberTheory.Transcendence.MixedTate

#check @algebraicIndependent_pi_primeLogs
#print axioms OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs

example : AlgebraicIndependent (algebraicClosure ℚ ℂ) Li2Project.base :=
  algebraicIndependent_pi_primeLogs

example : AlgebraicIndependent (algebraicClosure ℚ ℂ)
    (fun i : Option Nat.Primes =>
      Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ)))) :=
  algebraicIndependent_pi_primeLogs
