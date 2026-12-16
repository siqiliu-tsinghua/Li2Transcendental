import Li2Project.Orbit.Realization

open Li2Project OAI.NumberTheory.Transcendence Curves MixedTate

#check @FreeLine.assembled
#check @OneKummerTheory.assembled
#check @GeometricGeneric.assembled
#check @MTPaths.assembled
#check @MTGeo.assembled
#check @OneGeometric.assembled
#print Li2Project.weight_realization
#print Li2Project.prime_velocity
#print Li2Project.WeightAction
#print Li2Project.PrimeAction
#print Li2Project.PrimeDirection

example : ∃ D : Derivation ℚ ℂ ℂ, D piC = -2 * piC ∧
    (∀ z : ℂ, Complex.exp z ∈ algebraicClosure ℚ ℂ → D z = -2 * z) ∧
    ∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ →
      D (li2 z) = -4 * li2 z ∧ D (upper z) = -4 * upper z := weight_realization

example (p : Nat.Primes) : ∃ D : Derivation ℚ ℂ ℂ,
    D tatePeriod = 0 ∧ D piC = 0 ∧
    (∀ r : Nat.Primes, D (Real.log (r.val : ℝ)) = if p = r then 1 else 0) ∧
    ∀ q : ℚ, q ≠ 0 → q ≠ 1 →
      D (Complex.log q) = vp p q ∧ D (logB q) = -(vp p (1-q) : ℂ) ∧
      D (li2 q) = vp p q * logB q := by
  obtain ⟨D,h⟩ := prime_action p
  exact ⟨D,PrimeOrbit.fixed_tate h,h.1.1,h.1.2,fun q h0 h1 =>
    ⟨h.1.log_rat h0,h.1.log_complement h1,h.2 _ h0 h1⟩⟩

example : Preserves Scaling.value (Scaling.scaled 2) := scaling_realization 2

example (l : List (Nat.Primes × ℂ)) :
    Preserves PrimeOrbit.values (PrimeOrbit.word l PrimeOrbit.values) := prime_word l

example (p : OddPrime) (t : ℂ) :
    Preserves family (PrimeOrbit.translate p t) :=
  PrimeOrbit.translate_preserves prime_action p t

#print axioms Li2Project.Period.li2_eq_pathLi
#print axioms Li2Project.Period.weight_li2
#print axioms Li2Project.Period.derivative_li2
#print axioms Li2Project.weight_realization
#print axioms Li2Project.prime_velocity
#print axioms Li2Project.prime_action
#print axioms Li2Project.scaling_realization
#print axioms Li2Project.prime_word

namespace RealizationAudit
open Lean

private partial def visit (env : Environment) (c : Name) : StateM NameSet Unit := do
  if (← get).contains c then return
  modify (·.insert c)
  let some idx := env.getModuleIdxFor? c | return
  if !(`Li2Project).isPrefixOf env.header.moduleNames[idx.toNat]! then return
  let some v := env.find? c | return
  for dep in v.getUsedConstantsAsSet do visit env dep

run_cmd do
  let env ← getEnv
  let common := [``FreeLine.assembled, ``OneKummerTheory.assembled, ``GeometricGeneric.assembled,
    ``MTPaths.assembled, ``MTGeo.assembled, ``OneGeometric.assembled, ``block_geometric_of_mt,
    ``Li2Project.Period.li2_eq_pathLi]
  let targets := [
    (``weight_realization,[``weight_of_geometric,``Li2Project.Period.weight_li2,
      ``weightAction_of_offCut,``weight_on_cut]),
    (``prime_action,[``prime_velocity_of_geometric,``PrimeVelocity.toAction,``exists_primeDirection,
      ``Li2Project.Period.adjacent_velocity,``Li2Project.Period.derivative_li2,
      ``Li2Project.Period.project_direction,``primeAction_of_offCut])]
  for (target,deps) in targets do
    let (_, names) := (visit env target).run {}
    for dep in common ++ deps do
      unless names.contains dep do throwError "Missing dependency {dep} for {target}"
    for dep in names do
      if [`Li2Project.t4,`Li2Project.t4_symmetric,`Li2Project.t4_of_dirichlet].contains dep ||
          dep.toString.contains "DirichletOver" || (`FourRows).isPrefixOf dep then
        throwError "Unexpected dependency {dep}"
    logInfo m!"Checked {common.length + deps.length} required dependencies of {target}"

end RealizationAudit
