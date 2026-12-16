module

public import Li2Project.Catalan.BettiBasis
public import OAI.NumberTheory.Transcendence.Curves.Integrals.PathOps

/-!
The actual comparison in the integral basis with prefix γ₋.
The column span is the ordinary rational structure and the diagonal
has weights 0, 1, 1, 2, 2, 2, 2 in Tate units.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric
open OAI.NumberTheory.Transcendence Curves MixedTate Matrix
open Paths Magnus

variable [FreeLine]

abbrev Index := Word Bool 2

def comparison : M ℂ →ₗ[ℂ] M ℂ :=
  (positiveBasis.comparison 2 (poleForm poles) x y).comp (bettiChart ℂ).toLinearMap

theorem comparison_apply (v : M ℂ) :
    comparison v = positiveBasis.comparison 2 (poleForm poles) x y (bettiChart ℂ v) := rfl

theorem comparison_path (p : πpath x y) :
    comparison ((bettiChart ℂ).symm (positiveBasis.betti ℂ 2 p)) = hol p := by
  rw [comparison_apply, LinearEquiv.apply_symm_apply, PathBasis.comparison_betti]
  rfl

@[simp] theorem comparison_one : comparison 1 = baseCol := by
  rw [comparison_apply, bettiChart_one, PathBasis.comparison_betti]
  rfl

theorem comparison_marker (i : Bool) :
    positiveBasis.comparison 2 (poleForm poles) x x (bettiMarker ℂ i) = marker i := by
  rw [bettiMarker, map_sub, PathBasis.comparison_betti, PathBasis.comparison,
    PathBasis.lift_self, AlgHom.toLinearMap_apply, map_one]
  rfl

@[simp] theorem comparison_X (i : Bool) :
    comparison (Series.X i) = firstCol i := by
  rw [comparison_apply, bettiChart_X, PathBasis.comparison, PathBasis.lift_mul _ _ x x y,
    PathBasis.lift_betti, comparison_marker]
  rfl

@[simp] theorem comparison_pair (i j : Bool) :
    comparison (Series.W [i,j]) = secondCol i j := by
  rw [comparison_apply, bettiChart_apply, ← X_mul_X, map_mul (loopChart ℂ), loopChart_X, loopChart_X,
    ← mul_assoc, PathBasis.comparison, PathBasis.lift_mul _ _ x x y,
    PathBasis.lift_mul _ _ x x y, PathBasis.lift_betti, comparison_marker, comparison_marker]
  rfl

theorem comparison_delta : comparison (Δ ℂ) = delta := by
  rw [comparison_apply, bettiChart_delta, map_add, PathBasis.comparison_betti,
    PathBasis.comparison_betti]
  rfl

theorem comparison_pure {u : M ℂ} (hu : u ∈ J ℂ ^ 2) :
    comparison u = tatePeriod ^ 2 • u := by
  have h := mem_J_sq.mp hu
  have he := (seven (R := ℂ)).left_inv u
  change assemble (u []) (fun i => u [i]) (fun i j => u [i,j]) = u at he
  rw [← he]
  simp [assemble, h.1, h.2, quadratic, X_mul_X, secondCol_eq, smul_add, smul_smul, mul_comm]

theorem comparison_triangle :
    TriDeg (fun w : Index => (w.val.length : ℤ)) tatePeriod (Series.toMatrix comparison) := by
  rintro ⟨v,hv⟩ ⟨w,hw⟩ h
  rw [Series.toMatrix_apply]
  change comparison (Series.W w) v =
    if (⟨v,hv⟩ : Index) = ⟨w,hw⟩ then tatePeriod ^ (v.length : ℤ) else 0
  change (v.length : ℤ) ≤ w.length at h
  rcases w with _ | ⟨i, _ | ⟨j, _ | ⟨k, w⟩⟩⟩
  · have : v = [] := by simpa using h
    subst v
    simp
  · rcases v with _ | ⟨a, _ | ⟨b,w⟩⟩
    · simp [Series.W_singleton, BWord.ext_iff]
    · simp [Series.W_singleton, BWord.ext_iff, firstCol_single]
    · simp at h; omega
  · rw [comparison_pair, secondCol_eq, Series.smul_apply, Series.W_apply]
    simp only [BWord.ext_iff, smul_eq_mul, zpow_natCast]
    by_cases he : v = [i,j]
    · subst v; simp
    · simp [he, Ne.symm he]
  · simp at hw

/-- Betti to de Rham, with the path-coordinate convention of (4)–(6). -/
def PB : TMatrix Index := TMatrix.ofMatrix _ _ comparison_triangle

theorem PB_column (w : Index) : wordColumn PB w = comparison (Series.W w.val) := by
  apply Series.coeff_injective
  funext v
  rw [Series.coeff_eq, Series.coeff_eq, wordColumn_coeff]
  exact Series.toMatrix_apply _ _ _

theorem PB_spec : IsPathMatrix poles x y 2 PB := by
  refine ⟨fun _ => rfl, ?_⟩
  let F : M ℚ →ₗ[ℚ] M ℂ :=
    ((positiveBasis.comparison 2 (poleForm poles) x y).restrictScalars ℚ).comp
      (Series.extendScalars ℚ ℂ).toLinearMap
  have hp : Set.range (fun p : πpath x y => poleHolonomy poles (.fin 2) p) =
      F '' Set.range (positiveBasis.betti ℚ 2 : πpath x y → _) := by
    rw [← Set.range_comp]
    simp [F, Function.comp_def, poleHolonomy]
  have hw : Set.range (wordColumn PB) =
      F '' ((bettiChart ℚ) '' Set.range (Series.basis ℚ Bool 2)) := by
    rw [← Set.range_comp, ← Set.range_comp]
    apply congrArg Set.range
    funext w
    rw [PB_column, comparison_apply]
    change _ = positiveBasis.comparison 2 (poleForm poles) x y
      (Series.map (algebraMap ℚ ℂ) (bettiChart ℚ (Series.basis ℚ Bool 2 w)))
    rw [Series.basis_apply, map_bettiChart, Series.map_W]
  rw [ordinaryRat, hp, hw, ← Submodule.map_span, ← Submodule.map_span, PathBasis.span_betti]
  congr 1
  change Submodule.span ℚ ((bettiChart ℚ).toLinearMap '' Set.range (Series.basis ℚ Bool 2)) = ⊤
  rw [← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top,
    LinearMap.range_eq_top.mpr (bettiChart ℚ).surjective]

theorem PB_mem (v : M ℂ) : v.coeff ∈ PB.bet ↔ v ∈ ordinaryRat poles x y 2 :=
  PB_spec.mem_bet _

end Li2Project.Symmetric
