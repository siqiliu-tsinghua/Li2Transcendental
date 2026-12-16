module

public import Li2Project.Algebra.Pair
import OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods

public section

namespace Li2Project

theorem base_independent : AlgebraicIndependent (algebraicClosure ℚ ℂ) base :=
  OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs

theorem piC_transcendental : Transcendental (algebraicClosure ℚ ℂ) piC :=
  base_independent.transcendental none

theorem pi_transcendental : Transcendental ℚ Real.pi :=
  transcendental_real_of_complex piC_transcendental

end Li2Project
