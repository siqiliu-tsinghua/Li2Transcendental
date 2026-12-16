module

import Li2Project.Catalan.PeriodTransfer
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials
import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis

open OAI.NumberTheory.Transcendence Curves
open Li2Project Li2Project.Symmetric Li2Project.Symmetric.Etale Li2Project.Symmetric.Arithmetic

local instance : FreeLine := FreeLine.assembled
local instance : ProGalois := ProGalois.assembled
local instance : CurveTopo := CurveTopo.assembled
local instance : Curves.Perfect := Curves.Perfect.assembled
local instance : CoverReady False := CoverReadyQual.assembled

theorem transfer_checked : ∃ σ : Gal(ℂ/ℚ), KummerChoice σ ∧
    emb (coefficient σ) ≠ 0 ∧ ∀ t : ℂ, Preserves (entries PB.P.val) (orbit σ t) := by
  obtain ⟨σ,hs⟩ := exists_kummerChoice
  exact ⟨σ,hs,displacement_ne hs,preserves_orbit LoopD.DQual.assembled hs⟩

#check @transformed_col
#check @preserves_powers
#check @transfer_checked
#print axioms Li2Project.Symmetric.Arithmetic.displacement_ne
#print axioms Li2Project.Symmetric.Arithmetic.transformed_col
#print axioms Li2Project.Symmetric.Arithmetic.preserves_powers
#print axioms transfer_checked
