module

import Li2Project.Dilog.Tables

open Li2Project IntermediateField Set
local notation "k" => algebraicClosure ℚ ℂ

#check @Height.thirds_quarters
#check @FractionsThrough.absolute_trdeg
#check @ProperFractions.absolute_trdeg

example : Algebra.trdeg k (adjoin k (range (FractionsThrough.values 4))) = 3 := by
  rw [FractionsThrough.absolute_trdeg, ite_eq_right (by decide),
    show Height.count 4 = 3 by decide +kernel]
  norm_num

example : Algebra.trdeg k (adjoin k (range (ProperFractions.values 4))) = 4 := by
  rw [ProperFractions.absolute_trdeg, ite_eq_left (by decide),
    show Height.count 4 = 3 by decide +kernel]
  norm_num

example : Transcendental (adjoin k (range (FractionsThrough.values 4))) piC :=
  fun h => (by decide : ¬ 5 ≤ 4) ((FractionsThrough.pi_algebraic_iff 4).mp h)

example : IsAlgebraic (adjoin k (range (ProperFractions.values 4))) piC :=
  (ProperFractions.pi_algebraic_iff 4).mpr le_rfl

example : Algebra.trdeg k (adjoin k (range (FractionsThrough.values 100))) = 326 := by
  rw [FractionsThrough.absolute_trdeg, ite_eq_left (by decide),
    show Height.count 100 = 325 by decide +kernel]
  norm_num

example : Algebra.trdeg k (adjoin k (range fun x : ProperFractions 100 =>
    li2 (((x.num : ℚ) / x.den : ℚ) : ℂ))) = 326 := by
  change Algebra.trdeg k (adjoin k (range (ProperFractions.values 100))) = 326
  rw [ProperFractions.absolute_trdeg, ite_eq_left (by decide),
    show Height.count 100 = 325 by decide +kernel]
  norm_num

#print axioms Li2Project.Height.thirds_quarters
#print axioms Li2Project.Height.Covers.fixes_log
#print axioms Li2Project.FractionsThrough.pi_algebraic_iff
#print axioms Li2Project.ProperFractions.pi_algebraic_iff
#print axioms Li2Project.FractionsThrough.absolute_trdeg
#print axioms Li2Project.ProperFractions.absolute_trdeg
#print axioms Li2Project.trdeg_tables_eq_iff
