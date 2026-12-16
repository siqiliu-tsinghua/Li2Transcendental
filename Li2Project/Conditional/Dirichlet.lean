module

public import Li2Project.Algebra.Pair
public import Li2Project.Catalan.Value

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence.MixedTate

/-- Only one index of the full Dirichlet family is needed. -/
theorem t4_of_dirichlet {F : IntermediateField (algebraicClosure ℚ ℂ) ℂ}
    (hp : Transcendental (algebraicClosure ℚ ℂ) piC) (hm : piC ∈ F)
    (hd : AlgebraicIndependent F DLIndex.val) : T4 := by
  apply piPair_of_mem hp hm
  rw [← catalan_L_value]
  exact hd.transcendental DLIndex.catalan.val

theorem catalan_transcendental_of_t4 (h : T4) : Transcendental ℚ catalan :=
  transcendental_real_of_complex (AlgebraicIndependent.transcendental h (some ()))

end Li2Project
