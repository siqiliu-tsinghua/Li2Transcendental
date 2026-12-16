module

import Li2Project.Dilog.DirichletFamily
import Li2Project.Catalan.Value

open Li2Project OAI.NumberTheory.Transcendence MixedTate IntermediateField Set

#check @cyclotomic_trdeg
#check @cyclotomic_algebraic_iff
#check @cyclotomic_combinations_iff
#check @dirichlet_with_symbols_iff
#check @dirichlet_with_base

example : AlgebraicIndependent F1
    (Sum.elim (fun _ : Unit => (catalan : ℂ)) (fun s : OddPrime => li2 (s.val.val : ℂ)⁻¹)) := by
  let f : Unit ⊕ OddPrime → DLIndex ⊕ OddPrime := Sum.map (fun _ => DLIndex.catalan.val) id
  have hi : Function.Injective f := by
    rintro (⟨⟩ | s) (⟨⟩ | t) h <;> simp_all [f]
  convert dirichlet_reciprocals.comp f hi using 1
  funext i
  cases i
  · exact catalan_L_value.symm
  · rfl

example (i : DLIndex) : i.val ∈ cyclotomicPolylogField := dirichlet_mem_cyclotomic i

example (q : ℚ) (b : Bool) :
    IsAlgebraic cyclotomicPolylogField (ratValue b q) ↔
      q = 0 ∨ q = 1 ∨ q = -1 ∨ q = 1/2 ∨ q = 2 := by
  have h := independent_cyclotomic_iff (fun _ : Unit => q) (fun _ => b)
  rw [algebraicIndependent_unique_type_iff,linearIndependent_unique_iff] at h
  exact (not_iff_not.mp h).trans (liSymbol_eq_zero_iff q)

#print axioms Li2Project.independent_cyclotomic_iff
#print axioms Li2Project.cyclotomic_trdeg
#print axioms Li2Project.cyclotomic_reciprocals
#print axioms Li2Project.dirichlet_mem_cyclotomic
#print axioms Li2Project.dirichlet_reciprocals
#print axioms Li2Project.dirichlet_with_symbols_iff
#print axioms Li2Project.dirichlet_with_base
