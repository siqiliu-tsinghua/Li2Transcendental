module

public import Li2Project.Conditional.Cobar
public import Li2Project.Bridge.Curves
import Li2Project.Bridge.Realization

/-! A separate geometric check on the chosen seven-dimensional matrix.
The symmetric-path proof itself uses the ordinary path theorem directly. -/

public section

namespace Li2Project.Symmetric.Cellular
open OAI.NumberTheory.Transcendence Curves MumfordTate Groups

attribute [local instance] Bridge.freeLine

theorem path_cell_comparison :
    letI : FreeLine := Bridge.freeLine
    ∃ r : cell.Frames (algebraMap K ℂ) 0 Index,
      ((archRule qbar).obj r).dual = PB.toSys ∧ glDual r.period = PB.toSys.P := by
  obtain ⟨r,h⟩ := comparison_of_arch Bridge.archPath
  exact ⟨r,h,congrArg (fun z => z.P) h⟩

end Li2Project.Symmetric.Cellular
