module

import Li2Project.Conditional.Prime
import Li2Project.Algebra.Base

open Li2Project OAI.NumberTheory.Transcendence

#check @Li2Project.t2_of_prime_action
#check @Li2Project.t3_of_prime_action
#print Li2Project.PrimeAction
#print axioms Li2Project.base_independent
#print axioms Li2Project.pi_transcendental
#print axioms Li2Project.exists_primeDirection
#print axioms Li2Project.independent_sum_of_derivations
#print axioms Li2Project.t2_of_prime_action
#print axioms Li2Project.t3_of_prime_action

example : Transcendental ℚ Real.pi := Li2Project.pi_transcendental
example (p : Nat.Primes) : ∃ D : CDer, PrimeDirection p D :=
  exists_primeDirection base_independent p
