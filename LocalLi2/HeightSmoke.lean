module

import Li2Project.Dilog.Height

open Li2Project IntermediateField Set
local notation "k" => algebraicClosure ℚ ℂ

#check @supported_symbol_family
#check @FractionsThrough.bounded_family
#check @ProperFractions.rank

example (N : ℕ) :
    Algebra.trdeg (Height.field N Empty) (adjoin (Height.field N Empty)
      (range fun x : ProperFractions N => li2 ((x.num : ℚ) / x.den : ℚ))) =
      (↑((Nat.primeCounting N).choose 2) : Cardinal) :=
  ProperFractions.relative_trdeg N Empty

example : Algebra.trdeg (Height.field 100 Unit)
    (adjoin (Height.field 100 Unit) (range (FractionsThrough.values 100))) = 300 := by
  rw [FractionsThrough.relative_trdeg,
    show (Nat.primeCounting 100).choose 2 = 300 by decide +kernel]
  norm_num

example : Algebra.trdeg k (adjoin k (range
    (Sum.elim (Height.ground 100 Unit) (ProperFractions.values 100)))) = 327 := by
  rw [ProperFractions.total_trdeg,
    show Nat.primeCounting 100 = 25 by decide +kernel, Fintype.card_unit,
    show Nat.choose 25 2 = 300 by decide +kernel]
  norm_num

example : Algebra.trdeg k (adjoin k (range
    (Sum.elim (Height.ground 100 Empty) (FractionsThrough.values 100)))) = 326 := by
  rw [FractionsThrough.total_trdeg, show Nat.primeCounting 100 = 25 by decide +kernel,
    Fintype.card_empty, show Nat.choose 25 2 = 300 by decide +kernel]
  norm_num

#print axioms Li2Project.supported_symbol_family
#print axioms Li2Project.FractionsThrough.relative_trdeg
#print axioms Li2Project.FractionsThrough.total_trdeg
#print axioms Li2Project.ProperFractions.relative_trdeg
#print axioms Li2Project.ProperFractions.total_trdeg
