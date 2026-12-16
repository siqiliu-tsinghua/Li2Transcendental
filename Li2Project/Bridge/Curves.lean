module

public import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
public import OAI.NumberTheory.Transcendence.Curves.Paths.GalRel
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations

/-! The two instances that occur explicitly in the relative path statements. -/

public section

namespace Li2Project.Bridge
open OAI.NumberTheory.Transcendence.Curves

theorem freeLine : FreeLine := FreeLine.assembled
theorem proGalois : ProGalois := ProGalois.assembled

end Li2Project.Bridge
