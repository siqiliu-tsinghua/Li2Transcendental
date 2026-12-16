module

public import Li2Project.Orbit.RootStep
public import Mathlib.RingTheory.Derivation.Lie

/-! A weight −2 direction fixing π vanishes on every matrix of the
tangential path from 0 to 1 with poles 0 and 1. Its adjacent entries
after removing the Tate factors are rational. -/

@[expose] public noncomputable section

namespace Li2Project.Period
open OAI.NumberTheory.Transcendence Groups MixedTate Curves MumfordTate Matrix

variable {D E : CDer} {n : Type} [DecidableEq n] [Fintype n]

theorem adjacent_velocity_zero (p : TMatrix n) (hπ : D piC = 0)
    (ha : ∀ i j, p.deg i - p.deg j = 1 → p.unip i j ∈ Set.range (algebraMap ℚ ℂ))
    (i j : n) (h : p.deg i - p.deg j = 1) : p.toSys.velocityR D i j = 0 := by
  have ht : tatePeriod ∈ D.constField := deriv_tate hπ
  rw [RSys.velocityR_eq, TMatrix.toSys_P, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : p.deg i ≤ p.deg k
  · rw [Matrix.map_apply, p.triangular i k hk]
    split
    · rw [show D (tatePeriod ^ p.deg i) = 0 from zpow_mem ht _, zero_mul]
    · rw [map_zero, zero_mul]
  by_cases hj : p.deg k < p.deg j
  · have hn : k ≠ j := fun e => hj.ne (congrArg p.deg e)
    rw [p.triangular_inv k j hj.le, ite_eq_right hn, mul_zero]
  obtain ⟨a,he⟩ := ha i k (by omega)
  rw [p.unip_apply, eq_div_iff (zpow_ne_zero _ tatePeriod_ne_zero)] at he
  have hz : D (p.P i k) = 0 := by
    rw [← he, eq_ratCast]
    exact D.constField.mul_mem (SubfieldClass.ratCast_mem _ _) (zpow_mem ht _)
  rw [Matrix.map_apply, hz, zero_mul]

theorem adjacent_matrix_fixed (p : TMatrix n) (hπ : D piC = 0)
    (ha : ∀ i j, p.deg i - p.deg j = 1 → p.unip i j ∈ Set.range (algebraMap ℚ ℂ))
    (he : p.toSys.VelocityPart id (-2) D E) : matrixField qbar p.P ≤ E.constField := by
  apply (p.toSys.velocityR_zero_iff _).mp
  ext i j
  rw [TMatrix.velocity_part he, Matrix.zero_apply]
  split
  · exact adjacent_velocity_zero p hπ ha i j (by omega)
  · rfl

theorem commutator_matrix_fixed (p : TMatrix n) (hd : matrixField qbar p.P ≤ D.constField)
    (he : matrixField qbar p.P ≤ E.constField) : matrixField qbar p.P ≤ (⁅D,E⁆ : CDer).constField := by
  apply matrixField_le_iff.mpr
  intro i j
  have hx : D (p.P i j) = 0 := matrixField_le_iff.mp hd i j
  have hy : E (p.P i j) = 0 := matrixField_le_iff.mp he i j
  change ⁅D,E⁆ (p.P i j) = 0
  rw [Derivation.commutator_apply, hx, hy, map_zero, map_zero, sub_zero]

theorem projected_matrix_fixed (p : TMatrix n) {w : ℤ}
    (h : matrixField qbar p.P ≤ D.constField) (he : p.toSys.VelocityPart id w D E) :
    matrixField qbar p.P ≤ E.constField := by
  apply (p.toSys.velocityR_zero_iff _).mp
  ext i j
  rw [TMatrix.velocity_part he, (p.toSys.velocityR_zero_iff D).mpr h]
  split <;> rfl

variable [FreeLine]

def FixesZetaMatrices (D : CDer) : Prop :=
  ∀ n, matrixField qbar (liMatrix 1 n).P ≤ D.constField

theorem zeta_matrices_fixed (hp : PathConjugates) (hπ : D piC = 0)
    (he : WeightVelocity HGeometric (-2) D E) : FixesZetaMatrices E :=
  fun n => adjacent_matrix_fixed _ hπ (liMatrix_adjacent n) (he (Paths.liMatrix_match hp 1 n).fst)

omit [FreeLine] in
theorem FixesZetaMatrices.commutator (hd : FixesZetaMatrices D) (he : FixesZetaMatrices E) :
    FixesZetaMatrices ⁅D,E⁆ := fun n => commutator_matrix_fixed _ (hd n) (he n)

theorem FixesZetaMatrices.project (hd : FixesZetaMatrices D) (hp : PathConjugates)
    {w : ℤ} (he : WeightVelocity HGeometric w D E) : FixesZetaMatrices E :=
  fun n => projected_matrix_fixed _ (hd n) (he (Paths.liMatrix_match hp 1 n).fst)

theorem FixesZetaMatrices.mzv (hd : FixesZetaMatrices D) (hr : Hoffman.Realization) :
    mzvField ≤ D.constField :=
  Paths.mzvField_le hr _ hd

end Li2Project.Period
