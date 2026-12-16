module

public import Li2Project.Bridge.Curves
public import OAI.NumberTheory.Transcendence.MixedTate.MT.API
public import OAI.NumberTheory.Transcendence.MixedTate.OneGeometric
public import OAI.NumberTheory.Transcendence.MixedTate.OneKummer
import OAI.NumberTheory.Transcendence.Proofs.CommonPeriodFields

/-! Common geometric hypotheses for the weight projections and prime derivations. -/

public section

namespace Li2Project.Bridge
open OAI.NumberTheory.Transcendence.MixedTate

theorem oneKummer : OneKummerTheory := OneKummerTheory.assembled
theorem geometricGeneric : GeometricGeneric := GeometricGeneric.assembled
theorem mtPaths : MTPaths := MTPaths.assembled
theorem mtGeo : MTGeo := MTGeo.assembled
theorem oneGeometric : OneGeometric := OneGeometric.assembled
theorem shortF1 : ShortF1 := ShortF1.assembled

end Li2Project.Bridge
