module

public import Li2Project.Bridge.Curves
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Frame
public import OAI.NumberTheory.Transcendence.Curves.ShrinkSpec
public import OAI.NumberTheory.Transcendence.Curves.ComparisonSpec
public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Qual
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials
import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis

/-! Inputs shared by the symmetric path proof and its relative Čech formulation. -/

public section

namespace Li2Project.Bridge
open OAI.NumberTheory.Transcendence Curves

theorem curveTopo : CurveTopo := CurveTopo.assembled
theorem perfect : Curves.Perfect := Curves.Perfect.assembled
theorem coverReady : CoverReady False := CoverReadyQual.assembled
theorem pathStability : LoopD.DQual := LoopD.DQual.assembled

end Li2Project.Bridge
