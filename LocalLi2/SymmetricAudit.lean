import Li2Project.Catalan.Symmetric

open Li2Project
open Li2Project.Symmetric Li2Project.Symmetric.Etale Li2Project.Symmetric.Arithmetic
open OAI.NumberTheory.Transcendence Curves

#check @Li2Project.t4_symmetric_of_periods
#check @Li2Project.t4_symmetric
#check @Li2Project.catalan_transcendental_of_symmetric
#print Li2Project.t4_symmetric
#print Li2Project.t4_symmetric_of_periods
#check @Li2Project.Symmetric.Arithmetic.readAB_power

example : AlgebraicIndependent (algebraicClosure ℚ ℂ)
    (fun i : Option Unit => i.elim (Real.pi : ℂ) (fun _ =>
      ((∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ))) :=
  Li2Project.t4_symmetric

example : Transcendental ℚ catalan := Li2Project.catalan_transcendental_of_symmetric

#print axioms Li2Project.Symmetric.Arithmetic.preserves_total
#print axioms Li2Project.Symmetric.Arithmetic.comparison_skew
#print axioms Li2Project.Symmetric.Arithmetic.readAB_power
#print axioms Li2Project.Symmetric.Arithmetic.preserves_pair
#print axioms Li2Project.t4_symmetric
#print axioms Li2Project.catalan_transcendental_of_symmetric

/- Inspect actual proof terms, including auxiliary declarations created by tactics.
The check follows every reference inside this project and records the names
of direct references at the boundary with upstream libraries. -/
namespace SymmetricAudit
open Lean

private partial def visit (env : Environment) (c : Name) : StateM NameSet Unit := do
  if (← get).contains c then return
  modify (·.insert c)
  let some idx := env.getModuleIdxFor? c | return
  if !(`Li2Project).isPrefixOf env.header.moduleNames[idx.toNat]! then return
  let some v := env.find? c | return
  for dep in v.getUsedConstantsAsSet do
    visit env dep

run_cmd do
  let env ← getEnv
  let (_, names) := (visit env ``Li2Project.t4_symmetric).run {}
  let required := [
    ``AB_delta, ``AB_secondCol, ``Li2Project.Magnus.magnus_parity_of_transport,
    ``exists_kummerChoice, ``KummerChoice.swap, ``action_transport, ``action_iterate,
    ``exists_toZero, ``exists_conjugating_loop, ``inertia_by_loop, ``ToZero.inertia,
    ``ToZero.normalized, ``ToZero.swap, ``MeasuresLetter.turns_loop, ``KummerCover.equation,
    ``KummerCover.transport_apply, ``KummerCover.transport_eq, ``KummerCover.exchanges_sheets,
    ``KummerCover.odd_of_exchange,
    ``correction_zero, ``correction_one, ``frame_gal, ``frame_comparison, ``preserves_arithmetic,
    ``GLline_mem, ``totalG_line, ``PB_action_tate, ``preserves_identityComponent,
    ``preserves_rational_group, ``twist_component, ``preserves_via_rational,
    ``LoopD.DQual.assembled, ``readAB_power, ``piPair_of_orbit]
  for dep in required do
    unless names.contains dep do throwError "Missing path dependency {dep}"
    logInfo m!"Dependency found {dep}"
  for dep in names do
    if dep == `Li2Project.t4 || dep == `Li2Project.t4_of_dirichlet ||
        dep.toString.contains "DirichletOver" || dep.toString.contains "DLIndex" ||
        (`FourRows).isPrefixOf dep then
      throwError "Unexpected dependency {dep}"
  let adapted : List Name := [
    `OAI.NumberTheory.Transcendence.Deep.Absolute.PPOmegaAction,
    `OAI.NumberTheory.Transcendence.Deep.Absolute.PPProjective,
    `OAI.NumberTheory.Transcendence.Deep.Absolute.UnitComparison,
    `OAI.NumberTheory.Transcendence.Deep.Frob.Evaluation,
    `OAI.NumberTheory.Transcendence.Deep.Frob.RelayEval,
    `OAI.NumberTheory.Transcendence.Deep.Relative.ChartModel,
    `OAI.NumberTheory.Transcendence.Deep.Relative.Reflect,
    `OAI.NumberTheory.Transcendence.Geo.Deligne.MixedLog,
    `OAI.NumberTheory.Transcendence.Geo.Katz.Fiber,
    `OAI.NumberTheory.Transcendence.MumfordTate.M.MarkMarkerSpread]
  let oai := env.header.moduleNames.filter (fun m => (`OAI).isPrefixOf m)
  let localModules := env.header.moduleNames.filter (fun m => (`Li2Project).isPrefixOf m)
  logInfo m!"Imported {localModules.size} project modules and {oai.size} OAI modules"
  for m in env.header.moduleNames do
    if adapted.contains m then throwError "Unexpected adapted module {m}"
    if [`Li2Project.Catalan.Dirichlet, `Li2Project.Conditional.Dirichlet,
        `Li2Project.Catalan.Value].contains m || (`FourRows).isPrefixOf m then
      throwError "Unexpected import {m}"

end SymmetricAudit
