module

public import Li2Project.Catalan.Orbit

/-! The last step of the path proof, with its geometric inputs explicit. -/

public section

namespace Li2Project
open OAI.NumberTheory.Transcendence Curves
open Li2Project.Symmetric Li2Project.Symmetric.Arithmetic

theorem t4_symmetric_of_periods [FreeLine] [ProGalois] [CurveTopo] [Curves.Perfect]
    [CoverReady False] (d : LoopD.DQual) (hp : Transcendental qbar piC) : T4 := by
  obtain ⟨σ,hs⟩ := exists_kummerChoice
  exact piPair_of_orbit hp (moved σ) (moved_injective hs) (preserves_pair d hs)

end Li2Project
