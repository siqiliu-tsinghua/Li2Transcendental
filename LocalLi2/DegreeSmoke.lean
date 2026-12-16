module

import Li2Project.Dilog.Rank
import Li2Project.Arithmetic.Symmetries

open Li2Project IntermediateField Set
local notation "k" => algebraicClosure ℚ ℂ

#check @independent_iff_symbols
#check @independent_combinations_iff_symbols
#check @algebraic_iff_symbol_span
#check @rational_trdeg_finite

example {ι : Type*} (q : ι → ℚ) (b : ι → Bool) :
    AlgebraicIndependent k (Sum.elim pairLogs fun i =>
      if b i then upper (q i) else li2 (q i)) ↔
    LinearIndependent ℚ (fun i (u : PrimePair) =>
      ((vp u.1 (q i) * vp u.2 (1 - q i) - vp u.2 (q i) * vp u.1 (1 - q i) : ℤ) : ℚ)) :=
  independent_iff_symbols q b

example (q : ℚ) (b : Bool → Bool) :
    ¬ AlgebraicIndependent k (Sum.elim base fun i : Bool =>
      ratValue (b i) (if i then 1-q else q)) := by
  rw [independent_base_iff_symbols (fun i : Bool => if i then 1-q else q) b]
  intro h
  have he := (linearIndependent_iff'.mp h) {false,true} (fun _ => 1)
    (by simp [liSymbol_complement]) false (by simp)
  exact one_ne_zero he

example (q : ℚ) (b : Bool → Bool) :
    IsAlgebraic (adjoin logField {ratValue (b false) q}) (ratValue (b true) (1-q)) := by
  let u : Bool → ℚ := fun i => if i then 1-q else q
  have e := algebraic_iff_symbol_span u b (F := logField) le_rfl
    logField_le_pairLogsField {false} true
  rw [Set.image_singleton, Set.image_singleton] at e
  change IsAlgebraic (adjoin logField {ratValue (b false) q}) (ratValue (b true) (1-q)) ↔
    liSymbol (1-q) ∈ Submodule.span ℚ {liSymbol q} at e
  rw [liSymbol_complement] at e
  exact e.mpr (Submodule.neg_mem _ (Submodule.subset_span (mem_singleton _)))

example {ι : Type*} (q : ι → ℚ) (b : ι → Bool) :
    Algebra.trdeg pairLogsField (adjoin pairLogsField (range fun i => ratValue (b i) (q i))) =
      Module.rank ℚ (Submodule.span ℚ (range (liSymbol ∘ q))) :=
  rational_trdeg q b logField_le_pairLogsField le_rfl

#print axioms Li2Project.independent_iff_symbols
#print axioms Li2Project.independent_base_iff_symbols
#print axioms Li2Project.independent_combinations_iff_symbols
#print axioms Li2Project.algebraic_iff_symbol_span
#print axioms Li2Project.rational_trdeg
#print axioms Li2Project.combinations_trdeg

/- The public rank criterion needs the field and derivation definitions only. -/
open Lean in
run_cmd do
  let allowed := [`OAI.NumberTheory.Transcendence.Basic, `OAI.NumberTheory.Transcendence.Shared.CDer]
  for name in (← getEnv).header.moduleNames do
    if ((`OAI).isPrefixOf name && !allowed.contains name) ||
        (`Li2Project.Conditional).isPrefixOf name || (`Li2Project.Orbit).isPrefixOf name ||
        [`Li2Project.Rank.Values, `Li2Project.Rank.Frame].contains name then
      throwError "Unexpected implementation dependency in the rank criterion {name}"
