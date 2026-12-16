module

public import Li2Project.Analysis.Basic
public import OAI.NumberTheory.Transcendence.MixedTate.OneField
import OAI.NumberTheory.Transcendence.Exponential.Numerical.Independence
import Li2Project.Bridge.Geometric

/-! The one-motive field contains π and all logarithms of algebraic numbers. -/

public section

namespace Li2Project
open OAI.NumberTheory.Transcendence MixedTate

attribute [local instance] Bridge.oneKummer

theorem piC_mem_F1 : piC ∈ F1 := logField_le_F1 Exponential.pi_mem_logField

theorem log_mem_F1_of_exp {z : ℂ} (h : Complex.exp z ∈ qbar) : z ∈ F1 :=
  logField_le_F1 (mem_logField h)

end Li2Project
