module

public import OAI.NumberTheory.Transcendence.Curves.Cobar.ArchSpec
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Coda
import OAI.NumberTheory.Transcendence.Proofs.CommonPeriodFields

/-! Path realizations used for cellular comparison and the mixed Tate path law. -/

public section

namespace Li2Project.Bridge
open OAI.NumberTheory.Transcendence Curves MumfordTate MixedTate

theorem archPath : ArchPathRealization := ArchPathRealization.assembled
theorem ensemble : MT.Ensemble := MT.Ensemble.assembled

end Li2Project.Bridge
