module

import Li2Project.Dilog.PrimeBasis

open Li2Project
local notation "k" => algebraicClosure ℚ ℂ

#check @primeArgument_span
#check @primeArgument_span_all
#check @liSymbol_unique_expansion
#check @PrimeAction.primeCombination_diagonal

-- One choice works at every height and retains the prescribed arguments.
example : AlgebraicIndependent k
    (Sum.elim pairLogs fun u : OrderedPrimes => li2 (primeArgument u)) :=
  primeFamily_independent

example (u : OrderedPrimes) :
    ∃ a : ℕ, 0 < a ∧ a < u.val.2.val ∧ primeArgument u = (a : ℚ) / u.val.2.val :=
  primeArgument_mem u

example (s : OddPrime) : ∃ u : OrderedPrimes,
    u.val.2 = s.val ∧ primeArgument u = 1 / (s.val.val : ℚ) := by
  simpa only [one_div, reciprocal] using primeArgument_reciprocal s

example (x : PrimeRatio) :
    ∃ u : OrderedPrimes, u.val.2 = x.den.val ∧ primeArgument u = x.arg :=
  primeArgument_ratio x

example : ∃ f : Fin 300 ↪ FractionsThrough 100,
    AlgebraicIndependent k (Sum.elim pairLogs fun i =>
      li2 (((f i).num : ℚ) / (f i).den.val : ℚ)) := by
  have h : (Nat.primeCounting 100).choose 2 = 300 := by decide +kernel
  rw [← h]
  exact independent_prime_denominators 100

-- This is a second family, with normalized commutator coordinates.
example : AlgebraicIndependent k (Sum.elim pairLogs primeCombination) :=
  primeCombinations_independent

#print axioms Li2Project.primeArgument_span
#print axioms Li2Project.primeArgument_span_all
#print axioms Li2Project.liSymbol_unique_expansion
#print axioms Li2Project.primeFamily_independent
#print axioms Li2Project.independent_prime_denominators
#print axioms Li2Project.primeCombinations_independent
