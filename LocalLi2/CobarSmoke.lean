module

import Li2Project.Catalan.Cellular

open Li2Project Li2Project.Symmetric
open OAI.NumberTheory.Transcendence Curves MumfordTate Groups

#check @Faces.triple_empty
#check @Faces.transverse
#check @Cellular.square
#check @Cellular.cofaces
#check @Cellular.retract
#check @Cellular.comparison_of_arch

example [FreeLine] (ha : ArchPathRealization) :
    ∃ r : Cellular.cell.Frames (algebraMap Cellular.K ℂ) 0 Index,
      glDual r.period = PB.toSys.P := by
  obtain ⟨r,h⟩ := Cellular.comparison_of_arch ha
  exact ⟨r,congrArg (fun z => z.P) h⟩

#print axioms Li2Project.Symmetric.Faces.triple_empty
#print axioms Li2Project.Symmetric.Faces.transverse
#print axioms Li2Project.Symmetric.Cellular.retract
#print axioms Li2Project.Symmetric.Cellular.square
#print axioms Li2Project.Symmetric.Cellular.cofaces
#print axioms Li2Project.Symmetric.Cellular.comparison_of_arch

#check @Cellular.path_cell_comparison
#print axioms Li2Project.Symmetric.Cellular.path_cell_comparison

example :
    letI : FreeLine := Bridge.freeLine
    ∃ r : Cellular.cell.Frames (algebraMap Cellular.K ℂ) 0 Index,
      glDual r.period = PB.toSys.P := by
  let : FreeLine := Bridge.freeLine
  obtain ⟨r,_,h⟩ := Cellular.path_cell_comparison
  exact ⟨r,h⟩
