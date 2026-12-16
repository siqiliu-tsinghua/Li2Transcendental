module

import Li2Project.Dilog.PrimeLips
import Li2Project.Catalan.Value

open Li2Project OAI.NumberTheory.Transcendence MixedTate Hoffman

#check @odd_lips_independent
#check @zetaAndL_with_primeLips
#check @primeLips_independent

example : AlgebraicIndependent qbar (fun i : Nat.Primes × Bool =>
    if i.2 then upper (i.1.val : ℂ) else li2 (i.1.val : ℂ)) :=
  primeLips_independent

example : AlgebraicIndependent qbar (Sum.elim (fun _ : Unit => (catalan : ℂ)) primeLips) := by
  let g : Unit → (ℕ ⊕ Multi) ⊕ DLIndex.Nontriv := fun _ => .inr DLIndex.catalan
  have hi : Function.Injective (Sum.map g (id : Nat.Primes × Bool → Nat.Primes × Bool)) := by
    rintro (⟨⟩ | s) (⟨⟩ | t) h <;> simp_all [g]
  convert zetaAndL_with_primeLips.comp _ hi using 1
  funext i
  cases i
  · exact catalan_L_value.symm
  · rfl

example : ¬AlgebraicIndependent piField primeLips := by
  intro hi
  have h := hi.comp (fun b => (twoPrime,b)) (fun _ _ e => congrArg Prod.snd e)
  have h2 : AlgebraicIndependent piField (fun b => ratValue b 2) := by
    simpa [ratValue,primeLips,branchValue,twoPrime,Function.comp_def] using h
  have hp : piC ∈ piField := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  exact ((rat_lips_singleton_iff 2 hp piField_le_zetaConstants).mp h2).2 rfl

#print axioms Li2Project.odd_logs_over_log_two
#print axioms Li2Project.odd_lips_independent
#print axioms Li2Project.zetaAndL_with_primeLips
#print axioms Li2Project.primeLips_independent
