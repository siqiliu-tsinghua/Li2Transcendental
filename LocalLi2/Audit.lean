import Li2Project.Main

/-! Load private proofs to check all local declarations, including auxiliary ones.
The public statements and their axiom reports are checked in MainSmoke. -/

#print Li2Project.t4_symmetric

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : Nat := 0
  let mut upstream : Nat := 0
  let mut total : Nat := 0
  let mut proofs : Nat := 0
  for m in env.header.moduleNames do
    if (`OAI).isPrefixOf m then upstream := upstream + 1
    if (`FourRows).isPrefixOf m then
      throwError "Unexpected import {m}"
    if (`Li2Project).isPrefixOf m then
      modules := modules + 1
      let some i := env.getModuleIdx? m | throwError "Missing module {m}"
      for d in env.header.moduleData[i.toNat]!.constants do
        if d.isAxiom then throwError "Local postulate {d.name}"
        total := total + 1
        if d.isTheorem then proofs := proofs + 1
        for a in ← collectAxioms d.name do
          unless allowed.contains a do throwError "{d.name} depends on {a}"
  logInfo m!"Audited {total} local declarations ({proofs} theorems) in {modules} project modules"
  logInfo m!"Imported {upstream} OAI modules"
