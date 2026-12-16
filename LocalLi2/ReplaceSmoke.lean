module

import Li2Project.Dilog.Replace

open Li2Project
local notation "k" => algebraicClosure ℚ ℂ

#check @PrimeAction.ratValue_ne_zero_iff
#check @independent_replace_two
#check @allReciprocals_independent
#check @prime_powers_independent

-- The reciprocal part includes 2 and the logarithms are indexed by odd primes.
example : AlgebraicIndependent k (Sum.elim
    (fun i : Option OddPrime => i.elim (Real.pi : ℂ)
      (fun p => (Real.log (p.val.val : ℝ) : ℂ)))
    (fun p : Nat.Primes => li2 (p.val : ℂ)⁻¹)) := allReciprocals_independent

-- On the larger family, use the opposite lip at 2 or insert a negative argument.
example : AlgebraicIndependent k (Sum.elim oddCore fun _ : Unit => upper 2) := by
  simpa only [ratValue, ↓reduceIte, Rat.cast_ofNat] using
    independent_replace_two true (q := 2) (by decide +kernel)

example : AlgebraicIndependent k (Sum.elim oddCore fun _ : Unit => li2 (-3/4)) := by
  simpa only [ratValue, Bool.false_eq_true, ↓reduceIte, Rat.cast_div, Rat.cast_neg,
    Rat.cast_ofNat] using independent_replace_two false (q := -3/4) (by decide +kernel)

-- Replace every prime logarithm at once.
example : AlgebraicIndependent k
    (Sum.elim (piPair catalan) fun p : Nat.Primes => upper (p.val : ℂ)) := by
  simpa only [ratValue, ↓reduceIte, zpow_one, Rat.cast_natCast] using
    prime_powers_independent (fun _ => 1) (fun _ => true) (fun _ => one_ne_zero)

#print axioms Li2Project.PrimeAction.ratValue_ne_zero_iff
#print axioms Li2Project.independent_replace_two
#print axioms Li2Project.independent_add_half
#print axioms Li2Project.allReciprocals_independent
#print axioms Li2Project.prime_powers_independent
