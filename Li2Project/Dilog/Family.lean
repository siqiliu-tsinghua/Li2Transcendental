module

public import Li2Project.Statements
import Li2Project.Orbit.Derivations
import Li2Project.Conditional.Motion

/-! T3 for the entire indexed family, including log 2. -/

public section

namespace Li2Project

theorem t3 : T3 :=
  t3_of_prime_action base_independent prime_action

theorem t3_by_translation : T3 :=
  t3_of_translation base_independent (PrimeOrbit.translate_preserves prime_action)

end Li2Project
