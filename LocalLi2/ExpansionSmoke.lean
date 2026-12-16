module

import Li2Project.Dilog.Expansion
import Li2Project.Arithmetic.Symmetries

open Li2Project IntermediateField Set

#check @normalized_unique_expansion
#check @ratValue_unique_expansion
#check @adjoin_all_rationals

example (q : ℚ) :
    ∃! c : OrderedPrimes →₀ ℚ, upper q -
      Finsupp.linearCombination ℚ (fun u => li2 (primeArgument u)) c ∈ logField :=
  ratValue_unique_expansion le_rfl logField_le_pairLogsField q true

example {ι : Type*} (s : ι → ℚ) (b : ι → Bool) (q : ℚ) (u : Bool) :
    IsAlgebraic (adjoin logField (range fun i => ratValue (b i) (s i))) (ratValue u q) ↔
      ratValue u q ∈ adjoin logField (range fun i => ratValue (b i) (s i)) := by
  rw [algebraic_adjoin_ratValue_iff le_rfl logField_le_pairLogsField,
    mem_adjoin_ratValue_iff le_rfl logField_le_pairLogsField]

example (q : ℚ) (u b : Bool) :
    ratValue u q ∈ adjoin pairLogsField (range fun _ : Unit => ratValue b q⁻¹) := by
  apply (mem_adjoin_ratValue_iff logField_le_pairLogsField le_rfl
    (fun _ : Unit => q⁻¹) (fun _ => b) q u).mpr
  have e := Submodule.subset_span (R := ℚ) (mem_range_self
    (f := liSymbol ∘ (fun _ : Unit => q⁻¹)) ())
  rw [SetLike.mem_coe, Function.comp_apply, liSymbol_inv, Submodule.neg_mem_iff] at e
  exact e

#print axioms Li2Project.normalized_unique_expansion
#print axioms Li2Project.ratValue_unique_expansion
#print axioms Li2Project.mem_adjoin_ratValue_iff
#print axioms Li2Project.adjoin_all_rationals
