module

import Li2Project.Dilog.LipField

open Li2Project OAI.NumberTheory.Transcendence IntermediateField Set

#check @pi_degree_of_lips
#check @pi_primeLipField
#check @pi_degree_with_zetaAndL
#check @lips_mem_iff
#check @primeLipField_adjoin_pi

example :
    let P := adjoin (algebraicClosure ℚ ℂ) (range fun i : Nat.Primes × Bool =>
      if i.2 then upper i.1.val else li2 i.1.val)
    piC ^ 2 ∈ P ∧ piC ∉ P ∧ Module.finrank P (adjoin P ({piC} : Set ℂ)) = 2 :=
  pi_primeLipField

example (p : Nat.Primes) :
    piC * (Real.log p.val : ℂ) ∈ primeLipField ∧ (Real.log p.val : ℂ) ∉ primeLipField :=
  ⟨pi_mul_log_mem p,log_not_mem_primeLipField p⟩

example (p : Nat.Primes) : li2 (p.val : ℂ)⁻¹ ∈ primeLipField :=
  reciprocal_mem_primeLipField p

example : (adjoin qbar (range primeLips)).adjoinSet {piC} =
    adjoin qbar (range (Sum.elim base fun p : OddPrime => li2 (p.val.val : ℂ)⁻¹)) :=
  primeLipField_adjoin_pi

#print axioms Li2Project.sqrt_sum_not_mem
#print axioms Li2Project.pi_primeLipField
#print axioms Li2Project.pi_degree_with_zetaAndL
#print axioms Li2Project.log_not_mem_primeLipField
#print axioms Li2Project.primeLipField_adjoin_pi
