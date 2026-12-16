module

public import Li2Project.Statements
public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Index

/-! Identify the real series in the statement with the primitive mod-four L-value. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence.MixedTate

theorem catalan_L_value : DLIndex.catalan.val.val = (catalan : ℂ) := by
  rw [DLIndex.catalan_val_eq]
  simp [catalan]

theorem catalan_hasSum :
    HasSum (fun j : ℕ => (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2) catalan := by
  apply Complex.hasSum_ofReal.mp
  rw [← catalan_L_value]
  simpa using DLIndex.catalan_hasSum

end Li2Project
