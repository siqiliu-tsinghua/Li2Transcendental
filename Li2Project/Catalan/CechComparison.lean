module

public import Li2Project.Catalan.CechFrames
public import Li2Project.Catalan.Cellular
public import Li2Project.Catalan.TateSum
import Li2Project.Bridge.Arch
import Mathlib.Analysis.Complex.IsIntegral

/-!
Realize the seven path coordinates and the eighth Tate coordinate together.
Cohomology uses de Rham to Betti conventions. Both summands are dualized
to obtain the homological matrix used in the symmetric path argument.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Cellular

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence Curves Cell Groups MumfordTate
open Arithmetic

attribute [local instance] Bridge.freeLine Bridge.archTheory

abbrev embedding := algebraMap K ℂ

theorem embedding_algebraic : LandsIn embedding qbar := by
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional
    (Complex.isIntegral_I ℚ)
  exact .qbar_of_alg

/-- The comparison of the cohomological path object with relative H². -/
theorem pair_cell_comparison :
    letI : FreeLine := Bridge.freeLine
    ∃ r : cell.Frames embedding 0 Index,
      (pairFrames r).hsys.dual = PB.toSys ∧ glDual (pairFrames r).period = PB.toSys.P := by
  obtain ⟨r, hr, hp⟩ := path_cell_comparison
  refine ⟨r, ?_, ?_⟩
  · rw [pair_system]
    exact hr
  · rw [pair_period]
    exact hp

/-- Both the relative square and the multiplicative group are over ℚ(i). -/
def pathTate (r : pairCell.Frames embedding 2 Index) : HSys Total :=
  r.hsys.dual.sum hTate

attribute [local instance] Bridge.archTate

theorem tate_factor :
    ∃ t : (single (Gm K)).Frames embedding 1 Unit,
      t.hsys.dual = hTate ∧ glDual t.period = hTate.P := by
  exact ⟨Gm.frames embedding, gm_dual_hsys embedding,
    congrArg (fun z => z.P) (gm_dual_hsys embedding)⟩

theorem tate_matrix :
    hTate.P.val = tatePeriod • (1 : Matrix Unit Unit ℂ) := by
  ext i j
  cases i
  cases j
  simp [hTate_P_apply]

theorem direct_sum_comparison :
    letI : FreeLine := Bridge.freeLine
    ∃ r : pairCell.Frames embedding 2 Index,
      r.hsys.dual = PB.toSys ∧ HGeometric (pathTate r) ∧
        (pathTate r).P.val = totalP := by
  obtain ⟨a, ha, _⟩ := pair_cell_comparison
  refine ⟨pairFrames a, ha, ?_, ?_⟩
  · exact ((pairFrames a).hsys_geometric embedding_algebraic).dual.sum geometric_hTate
  · rw [pathTate, ha, RSys.sum_P, glSum_val]
    dsimp only
    rw [tate_matrix]
    rfl

end Li2Project.Symmetric.Cellular
