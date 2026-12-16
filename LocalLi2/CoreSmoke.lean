module

import Li2Project.Core

/-! Public entry point used by the examples in both READMEs. -/

open Li2Project

example : T1Iff := t1_iff
example : T2Iff := t2_iff
example : T3 := t3
example : AlgebraicIndependent (algebraicClosure ℚ ℂ) joint := joint_independent
example : T4 := t4
example : T4 := t4_symmetric
example : Transcendental ℚ catalan := catalan_transcendental

example {z : ℂ} (hz : IsAlgebraic ℚ z) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (piPair (upper z)) ↔
      z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 :=
  (t2_iff z hz).2

#print axioms Li2Project.t1_iff
#print axioms Li2Project.t2_iff
#print axioms Li2Project.t3
#print axioms Li2Project.joint_independent
#print axioms Li2Project.t4
#print axioms Li2Project.t4_symmetric

open Lean in
run_cmd do
  for name in (← getEnv).header.moduleNames do
    if (`OAI).isPrefixOf name || (`Li2Project.Bridge).isPrefixOf name ||
        (`Li2Project.Orbit).isPrefixOf name || (`Li2Project.Rank).isPrefixOf name then
      throwError "Unexpected import from the main statements {name}"
