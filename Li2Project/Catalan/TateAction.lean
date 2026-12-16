module

public import Li2Project.Catalan.Representation

/-!
On the full arithmetic image the Tate line transforms by the cyclotomic
character. The same factor occurs in the 0-letter diagonal entry of the
path matrix. This works without restricting to the cyclotomic kernel.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Arithmetic
open OAI.NumberTheory.Transcendence Curves Schanuel.Kummer Matrix
open Magnus Etale

variable [FreeLine] [ProGalois] (σ : fixI) (e : ℤ_[2] →+* ℂ)

theorem push_word_single (p : πpath x x) (i : Bool) :
    push σ.val x x (positiveBasis.betti ℤ_[2] 2 p) [i] =
      (χ σ.val).val * positiveBasis.betti ℤ_[2] 2 p [i] := by
  obtain ⟨q,h⟩ := exists_rel (fixes_x σ) (fixes_x σ) (.of p)
  have k := (turns_loop (.of p) i).galois (turns_loop q i) h
  rw [← push_eval h] at k
  simpa only [words, PathBasis.proBetti_of, shift_zero, add_zero] using k

theorem push_marker_single (i j : Bool) :
    push σ.val x x (bettiMarker ℤ_[2] i) [j] =
      (χ σ.val).val * (if j = i then 1 else 0) := by
  rw [← bettiMarker_single, bettiMarker, map_sub, push_one, Series.sub_apply,
    Series.sub_apply, push_word_single]
  simp

theorem action_X_nil (i : Bool) : action σ.val (Series.X i) [] = 0 := by
  have h := congrArg (fun v : Module₂ => v []) (action_spec σ.val (Series.X i))
  simp only [bettiChart_apply, push_nil] at h
  simpa [loopChart_nil] using h

theorem action_X_single (i j : Bool) :
    action σ.val (Series.X i) [j] = (χ σ.val).val * (if j = i then 1 else 0) := by
  have h := action_spec σ.val (Series.X i)
  rw [bettiChart_apply, bettiChart_X, push_mul σ.val x x y] at h
  have a := congrArg (fun v : Module₂ => v [j]) h
  simpa only [mul_single, PathBasis.betti_nil, one_mul, loopChart_nil, action_X_nil,
    mul_zero, add_zero, loopChart_single, push_nil, bettiMarker_nil, push_marker_single] using a

theorem comparison_action_X (i j : Bool) :
    comparison (Series.map e (action σ.val (Series.X i))) [j] =
      e (χ σ.val).val * (if j = i then tatePeriod else 0) := by
  let u := Series.map e (action σ.val (Series.X i))
  have hu : u - e (χ σ.val).val • Series.X i ∈ J ℂ ^ 2 := by
    apply mem_J_sq.mpr
    constructor
    · simp [u, action_X_nil]
    · intro k
      simp [u, action_X_single, Series.X_apply, eq_comm, apply_ite e]
  have h := congrArg (fun v : M ℂ => v [j]) (comparison_pure hu)
  rw [map_sub, map_smul, comparison_X] at h
  have hf := (mem_J_sq.mp hu).2 j
  simp only [Series.sub_apply, Series.smul_apply, firstCol_single, smul_eq_mul] at h hf
  rw [hf, mul_zero, sub_eq_zero] at h
  exact h

def pathAction := (Series.toMatrix (action σ.val)).map e

theorem action_col (w : Index) :
    pathAction σ e *ᵥ (column ℂ w).coeff =
      (Series.map e (action σ.val (column ℤ_[2] w))).coeff := by
  rw [pathAction, ← map_column e w, map_mv]

theorem PB_action (v w : Index) :
    (PB.P.val * pathAction σ e) v w =
      comparison (Series.map e (action σ.val (column ℤ_[2] w))) v.val := by
  have hc : (pathAction σ e).col w = (Series.map e (action σ.val (column ℤ_[2] w))).coeff := by
    funext i
    rw [Matrix.col_apply, pathAction, Matrix.map_apply, Series.toMatrix_apply, Series.coeff_eq,
      Series.map_apply]
    rfl
  change ((Series.toMatrix comparison * pathAction σ e).col w) v = _
  rw [Matrix.col_mul_eq_mulVec_col, hc, Series.toMatrix_mulVec, Series.coeff_eq]

theorem PB_action_tate :
    (PB.P.val * pathAction σ e) firstWord firstWord = e (χ σ.val).val * tatePeriod := by
  rw [PB_action]
  exact (comparison_action_X σ e false false).trans (by simp)

theorem total_action :
    totalP * (representation e σ).val =
      fromBlocks (PB.P.val * pathAction σ e) 0 0
        ((e (χ σ.val).val * tatePeriod) • (1 : Matrix Unit Unit ℂ)) := by
  rw [totalP, representation_val, fromBlocks_multiply]
  simp [pathAction, smul_smul, mul_comm]

end Li2Project.Symmetric.Arithmetic
