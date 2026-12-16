module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-! Archimedean comparison and the realization of the Tate summand. -/

public section

namespace Li2Project.Bridge
open OAI.NumberTheory.Transcendence.MumfordTate

theorem archTheory : ArchTheory := ArchTheory.assembled
theorem archTate : ArchTateTheory := ArchTateTheory.assembled

end Li2Project.Bridge
