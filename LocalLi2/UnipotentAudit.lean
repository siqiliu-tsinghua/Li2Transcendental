module

import Li2Project.Orbit.Zariski
import Li2Project.Catalan.Representation
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations

open Li2Project Li2Project.Symmetric Li2Project.Symmetric.Etale Li2Project.Symmetric.Arithmetic
open OAI.NumberTheory.Transcendence Curves Matrix

local instance : FreeLine := FreeLine.assembled
local instance : ProGalois := ProGalois.assembled

theorem component_checked :
    ∃ σ : Gal(ℂ/ℚ), KummerChoice σ ∧ (totalG σ 1 - 1) ^ 2 = 0 ∧
      ∀ t : ℂ, totalG σ t = IsNilpotent.exp (t • (totalG σ 1 - 1)) ∧
        GLline σ t ∈ arithmeticComponent (representation emb) := by
  obtain ⟨σ,hs⟩ := exists_kummerChoice
  exact ⟨σ,hs,logG_sq σ,fun t => ⟨totalG_exp σ t, GLline_mem hs t⟩⟩

#check @component_checked
#check @preserves_component
#check @Li2Project.line_in_component
#print axioms Li2Project.line_in_component
#print axioms Li2Project.preserves_component
#print axioms Li2Project.Symmetric.Arithmetic.map_integralShear
#print axioms Li2Project.Symmetric.Arithmetic.representation_choice
#print axioms Li2Project.Symmetric.Arithmetic.GLline_mem
#print axioms component_checked
