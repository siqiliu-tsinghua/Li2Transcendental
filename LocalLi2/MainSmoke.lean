module

import Li2Project.Main

/-! Statements and axiom reports available to clients importing the full library. -/

open Li2Project

#print Li2Project.kernel
#print Li2Project.inner
#print Li2Project.core
#print Li2Project.li2
#print Li2Project.upper
#print Li2Project.catalan
#print Li2Project.base
#print Li2Project.family
#print Li2Project.withPrimeRatios
#print Li2Project.piPair
#print Li2Project.T1
#print Li2Project.T1Iff
#print Li2Project.T2
#print Li2Project.T2Iff
#print Li2Project.T3
#print Li2Project.T4

example : T1 := t1
example : T1Iff := t1_iff
example : T2 := t2
example : T2Iff := t2_iff
example : T3 := t3
example : T4 := t4
example : T4 := t4_symmetric
example : T4 := t4_relative
example : Transcendental ℚ catalan := catalan_transcendental
example : Transcendental ℚ Real.pi := pi_transcendental

/- Freeze the integral, both lips, and the index sets independently of the abbreviations. -/
example (z : ℂ) : core z =
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, z / (1 - (s : ℂ) * t * z) := rfl

example (z : ℂ) : li2 z =
    if z = 1 then (Real.pi : ℂ)^2/6
    else if z.im = 0 ∧ 1 < z.re then
      (Real.pi : ℂ)^2/3 - (Real.log z.re : ℂ)^2/2 - core z⁻¹ -
        Complex.I * (Real.pi : ℂ) * Real.log z.re
    else core z := rfl

example : ∀ z : ℂ, IsAlgebraic ℚ z → z ≠ 0 →
    Transcendental ℚ (li2 z) ∧ Transcendental ℚ (star (li2 (star z))) := t1

example : ∀ z : ℂ, IsAlgebraic ℚ z →
    (Transcendental ℚ (li2 z) ↔ z ≠ 0) ∧
    (Transcendental ℚ (star (li2 (star z))) ↔ z ≠ 0) := t1_iff

example : ∀ z : ℂ, IsAlgebraic ℚ z →
    (AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i : Option Unit => i.elim (Real.pi : ℂ) (fun _ => li2 z)) ↔
        z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1) ∧
    (AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i : Option Unit => i.elim (Real.pi : ℂ) (fun _ => star (li2 (star z)))) ↔
        z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1) := t2_iff

example : ∀ q : ℚ, q ≠ 0 → q ≠ 1 → q ≠ -1 →
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i : Option Unit => i.elim (Real.pi : ℂ) (fun _ => li2 q)) ∧
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i : Option Unit => i.elim (Real.pi : ℂ) (fun _ => star (li2 (star (q : ℂ))))) := t2

example : AlgebraicIndependent (algebraicClosure ℚ ℂ)
    (Sum.elim (fun i : Option Nat.Primes =>
      i.elim (Real.pi : ℂ) (fun p => (Real.log (p.val : ℝ) : ℂ)))
      (fun p : {p : Nat.Primes // p.val ≠ 2} => li2 (p.val.val : ℂ)⁻¹)) := t3

example : AlgebraicIndependent (algebraicClosure ℚ ℂ)
    (fun i : Option Unit => i.elim (Real.pi : ℂ) (fun _ =>
      ((∑' j : ℕ, (-1 : ℝ)^j / ((2*j+1 : ℕ) : ℝ)^2 : ℝ) : ℂ))) := t4

example : AlgebraicIndependent (algebraicClosure ℚ ℂ)
    (fun i : Option Unit => i.elim (Real.pi : ℂ) (fun _ =>
      ((∑' j : ℕ, (-1 : ℝ)^j / ((2*j+1 : ℕ) : ℝ)^2 : ℝ) : ℂ))) := t4_symmetric

example : Transcendental ℚ (∑' j : ℕ, (-1 : ℝ)^j / ((2*j+1 : ℕ) : ℝ)^2) :=
  catalan_transcendental

#check @Li2Project.li2_zero
#check @Li2Project.li2_lower_limit
#check @Li2Project.li2_upper_limit
#check @Li2Project.Period.li2_eq_pathLi
#check @Li2Project.weight_realization
#check @Li2Project.scaling_realization
#check @Li2Project.prime_velocity
#check @Li2Project.prime_action
#check @Li2Project.prime_word
#check @Li2Project.Symmetric.PB_spec
#check @Li2Project.Symmetric.Cellular.path_cell_comparison
#check @Li2Project.Symmetric.Cellular.direct_sum_comparison
#check @Li2Project.Symmetric.Cellular.relative_orbit
#check @Li2Project.Symmetric.Etale.action_iterate
#check @Li2Project.Symmetric.Arithmetic.preserves_via_rational
#check @Li2Project.t1
#check @Li2Project.t2
#check @Li2Project.t3
#check @Li2Project.t4
#check @Li2Project.t4_symmetric
#check @Li2Project.t4_relative
#check @Li2Project.joint_independent
#check @Li2Project.withPrimeRatios_independent
#check @Li2Project.independent_of_symbols
#check @Li2Project.independent_symbol_subfamily
#check @Li2Project.independent_single_rat_iff
#check @Li2Project.allReciprocals_independent
#check @Li2Project.prime_powers_independent
#check @Li2Project.FractionsThrough.rank
#check @Li2Project.primeArgument_span_all
#check @Li2Project.primeFamily_independent
#check @Li2Project.primeCombinations_independent
#check @Li2Project.Rank.rational_functional
#check @Li2Project.independent_iff_symbols
#check @Li2Project.algebraic_iff_symbol_span
#check @Li2Project.rational_trdeg
#check @Li2Project.FractionsThrough.total_trdeg
#check @Li2Project.ProperFractions.total_trdeg
#check @Li2Project.normalized_independent_iff
#check @Li2Project.symbol_zero_iff_relation
#check @Li2Project.ratValue_unique_expansion
#check @Li2Project.adjoin_all_rationals
#check @Li2Project.FractionsThrough.absolute_trdeg
#check @Li2Project.ProperFractions.absolute_trdeg
#check @Li2Project.root_transcendental
#check @Li2Project.log_projection
#check @Li2Project.independent_logOrDilog
#check @Li2Project.pi_li2_algebraic_iff
#check @Li2Project.pi_upper_algebraic_iff

#print axioms Li2Project.li2_zero
#print axioms Li2Project.li2_lower_limit
#print axioms Li2Project.li2_upper_limit
#print axioms Li2Project.Period.li2_eq_pathLi
#print axioms Li2Project.weight_realization
#print axioms Li2Project.scaling_realization
#print axioms Li2Project.prime_velocity
#print axioms Li2Project.prime_action
#print axioms Li2Project.prime_word
#print axioms Li2Project.Symmetric.PB_spec
#print axioms Li2Project.Symmetric.Cellular.path_cell_comparison
#print axioms Li2Project.Symmetric.Cellular.direct_sum_comparison
#print axioms Li2Project.Symmetric.Cellular.relative_orbit
#print axioms Li2Project.Symmetric.Etale.action_iterate
#print axioms Li2Project.Symmetric.Arithmetic.preserves_via_rational
#print axioms Li2Project.t1
#print axioms Li2Project.t1_iff
#print axioms Li2Project.t2
#print axioms Li2Project.t2_iff
#print axioms Li2Project.t3
#print axioms Li2Project.t4
#print axioms Li2Project.t4_symmetric
#print axioms Li2Project.t4_relative
#print axioms Li2Project.catalan_transcendental
#print axioms Li2Project.pi_transcendental
#print axioms Li2Project.t1_by_scaling
#print axioms Li2Project.t2_by_motion
#print axioms Li2Project.t3_by_translation
#print axioms Li2Project.joint_independent
#print axioms Li2Project.withPrimeRatios_independent
#print axioms Li2Project.independent_of_symbols
#print axioms Li2Project.independent_symbol_subfamily
#print axioms Li2Project.independent_single_rat_iff
#print axioms Li2Project.allReciprocals_independent
#print axioms Li2Project.prime_powers_independent
#print axioms Li2Project.FractionsThrough.rank
#print axioms Li2Project.primeArgument_span_all
#print axioms Li2Project.primeFamily_independent
#print axioms Li2Project.primeCombinations_independent
#print axioms Li2Project.Rank.rational_functional
#print axioms Li2Project.independent_iff_symbols
#print axioms Li2Project.algebraic_iff_symbol_span
#print axioms Li2Project.rational_trdeg
#print axioms Li2Project.FractionsThrough.total_trdeg
#print axioms Li2Project.ProperFractions.total_trdeg
#print axioms Li2Project.normalized_independent_iff
#print axioms Li2Project.symbol_zero_iff_relation
#print axioms Li2Project.ratValue_unique_expansion
#print axioms Li2Project.adjoin_all_rationals
#print axioms Li2Project.FractionsThrough.absolute_trdeg
#print axioms Li2Project.ProperFractions.absolute_trdeg
#print axioms Li2Project.root_transcendental
#print axioms Li2Project.log_projection
#print axioms Li2Project.degree_two_projection
#print axioms Li2Project.cyclotomic_direction
#print axioms Li2Project.cyclotomic_trdeg
#print axioms Li2Project.cyclotomic_reciprocals
#print axioms Li2Project.dirichlet_reciprocals
#print axioms Li2Project.dirichlet_with_symbols_iff
#print axioms Li2Project.dirichlet_with_base
#print axioms Li2Project.zeta_trdeg
#print axioms Li2Project.gradient_trdeg
#print axioms Li2Project.absolute_ratValues_trdeg
#print axioms Li2Project.pi_with_ratValues_iff
#print axioms Li2Project.independent_lips_iff
#print axioms Li2Project.pi_lips_iff
#print axioms Li2Project.pi_ratLips_iff
#print axioms Li2Project.rat_lips_singleton_iff
#print axioms Li2Project.primeLips_independent
#print axioms Li2Project.zetaAndL_with_primeLips
#print axioms Li2Project.pi_primeLipField
#print axioms Li2Project.pi_degree_with_zetaAndL
#print axioms Li2Project.primeLipField_adjoin_pi
#print axioms Li2Project.zetaAndL_with_symbols_iff
#print axioms Li2Project.zetaAndL_with_base
#print axioms Li2Project.zetaAndL_with_logOrDilog
#print axioms Li2Project.transcendental_over_zetaConstants_iff
#print axioms Li2Project.independent_logOrDilog
#print axioms Li2Project.pi_li2_algebraic_iff
#print axioms Li2Project.pi_upper_algebraic_iff
#print axioms Li2Project.Imaginary.preserves_power

open Lean in
run_cmd do
  for name in (← getEnv).header.moduleNames do
    if (`OAI.NumberTheory.Transcendence.Proofs).isPrefixOf name ||
        [`Li2Project.Rank.PathScore, `Li2Project.Rank.Law, `Li2Project.Rank.Functional].contains name then
      throwError "Unexpected implementation dependency in the public interface {name}"
