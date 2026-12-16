module

import Li2Project.Catalan.RationalAction
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials
import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis

open OAI.NumberTheory.Transcendence Curves Matrix Groups
open Li2Project Li2Project.Symmetric Li2Project.Symmetric.Etale Li2Project.Symmetric.Arithmetic

local instance : FreeLine := FreeLine.assembled
local instance : ProGalois := ProGalois.assembled
local instance : CurveTopo := CurveTopo.assembled
local instance : Curves.Perfect := Curves.Perfect.assembled
local instance : CoverReady False := CoverReadyQual.assembled

theorem rational_checked : ∃ H : Subgroup (GL Total ℂ),
    ZClosed (H : Set (GL Total ℂ)) ∧ DefinedOver ℚ (H : Set (GL Total ℂ)) ∧
    ZConnected (H : Set (GL Total ℂ)) ∧
    (∀ u ∈ H, Preserves (entries totalP) (entries (totalP * u.val))) ∧
      ∃ σ : Gal(ℂ/ℚ), KummerChoice σ ∧ emb (coefficient σ) ≠ 0 ∧
        (∀ t : ℂ, GLline σ t ∈ H) := by
  obtain ⟨σ,hs⟩ := exists_kummerChoice
  exact ⟨rationalGroup emb, rationalGroup_closed emb, rationalGroup_defined emb,
    rationalGroup_connected emb, fun _ => preserves_rationalGroup emb LoopD.DQual.assembled,
    σ,hs,displacement_ne hs,GLline_mem_rational hs⟩

#check @rational_checked
#check @Li2Project.Symmetric.Arithmetic.rationalGroup_minimal
#print axioms Li2Project.preserves_rational_group
#print axioms Li2Project.Symmetric.Arithmetic.twist_component
#print axioms Li2Project.Symmetric.Arithmetic.preserves_rationalGroup
#print axioms rational_checked
