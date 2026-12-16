module

public import Li2Project.Orbit.Derivations
public import Li2Project.Orbit.Scaling
public import Li2Project.Orbit.Words

/-! Finite actions obtained by integrating the weight and prime derivations. -/

public section

namespace Li2Project

theorem scaling_realization (t : ℂ) : Preserves Scaling.value (Scaling.scaled t) :=
  Scaling.preserves weight_realization.choose_spec t

theorem prime_word (l : List (Nat.Primes × ℂ)) :
    Preserves PrimeOrbit.values (PrimeOrbit.word l PrimeOrbit.values) :=
  PrimeOrbit.word_preserves prime_action l

end Li2Project
