module

import Li2Project.Arithmetic.PrimeFraction

open Li2Project

#check @Residue.short_mul
#check @Residue.vanishing
#check @primeSymbolSpan_eq_coordSpan
#check @FractionsThrough.rank
#check @primeCoefficients_spec

example (N : ℕ) :
    symbolRank (fun x : FractionsThrough N => (x.num : ℚ) / x.den.val) =
      (Nat.primeCounting N).choose 2 := FractionsThrough.rank N

example : symbolRank (FractionsThrough.arg (N := 2)) = 0 := by
  rw [FractionsThrough.rank]
  decide +kernel

example : symbolRank (FractionsThrough.arg (N := 13)) = 15 := by
  rw [FractionsThrough.rank]
  decide +kernel

example : symbolRank (FractionsThrough.arg (N := 100)) = 300 := by
  rw [FractionsThrough.rank]
  decide +kernel

example (u v : OrderedPrimes) : Finsupp.linearCombination ℚ
    (liSymbol ∘ FractionsThrough.arg) (primeCoefficients u) v.val =
      if u = v then 1 else 0 := by
  rw [primeCoefficients_spec, primeWedge_eval u.property v.property]
  simp only [Subtype.val_inj]

#print axioms Li2Project.Residue.vanishing
#print axioms Li2Project.primeSymbolSpan_eq_coordSpan
#print axioms Li2Project.FractionsThrough.rank
#print axioms Li2Project.primeCoefficients_spec
