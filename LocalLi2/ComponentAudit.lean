module

import Li2Project.Catalan.ComponentAction
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials
import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis

open OAI.NumberTheory.Transcendence Curves Matrix
open Li2Project Li2Project.Symmetric Li2Project.Symmetric.Arithmetic

local instance : FreeLine := FreeLine.assembled
local instance : ProGalois := ProGalois.assembled
local instance : CurveTopo := CurveTopo.assembled
local instance : Curves.Perfect := Curves.Perfect.assembled
local instance : CoverReady False := CoverReadyQual.assembled

theorem identity_checked (e : ℤ_[2] →+* ℂ) {u : GL Total ℂ}
    (hu : u ∈ arithmeticComponent (representation e)) :
    Preserves (entries totalP) (entries (totalP * u.val)) :=
  preserves_identityComponent e LoopD.DQual.assembled hu

#check @identity_checked
#check @PB_action_tate
#check @preserves_arithmetic
#print axioms Li2Project.Symmetric.Arithmetic.PB_action_tate
#print axioms Li2Project.Symmetric.Arithmetic.columns_action
#print axioms Li2Project.Symmetric.Arithmetic.preserves_arithmetic
#print axioms Li2Project.Symmetric.Arithmetic.preserves_via_component
#print axioms identity_checked
