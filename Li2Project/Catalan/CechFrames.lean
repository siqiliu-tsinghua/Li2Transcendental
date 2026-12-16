module

public import Li2Project.Catalan.CechCohomology
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory

/-!
Transport of both cohomological bases to the relative Čech complex.
The maps in Betti and de Rham coordinates are identities. Naturality
therefore preserves the period matrix and every Hodge action.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Cellular

open AlgebraicGeometry Module Matrix
open OAI.NumberTheory.Transcendence Cell Groups MumfordTate

private lemma coordinates_one {k : Type} [Field k] (s : k →+* ℂ)
    {n : Type} [Fintype n] [DecidableEq n]
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    (a : Basis n k V) (b : Basis n k W) (f : V →ₗ[k] W)
    (h : ∀ i, f (a i) = b i) : LinearMap.toMatrixOver s a b f = 1 := by
  rw [LinearMap.toMatrixOver, LinearMap.toMatrix_eq_basisToMatrix, Function.comp_def,
    funext h, Basis.toMatrix_self]
  exact Matrix.map_one _ (map_zero s) (map_one s)

variable {n : Type} {s : K →+* ℂ} (r : cell.Frames s 0 n)

def relativeFrames : relativeCell.Frames s 0 n where
  b := r.b.map (betti s ℚ 0)
  d := r.d.map (deRham 0)

def pairFrames : pairCell.Frames s 2 n where
  b := r.b.map (bettiH2 s ℚ)
  d := r.d.map deRhamH2

variable [DecidableEq n] [Fintype n]

lemma betti_coordinates :
    pullMat s fromRelative r.b (relativeFrames r).b = 1 := by
  apply coordinates_one
  intro j
  rw [relativeFrames, Basis.map_apply]
  rfl

lemma deRham_coordinates :
    LinearMap.toMatrixOver s r.d (relativeFrames r).d (pullD 0 fromRelative) = 1 := by
  apply coordinates_one
  intro j
  rw [relativeFrames, Basis.map_apply]
  rfl

lemma shift_betti_coordinates :
    shiftMat s (show (2 : ℤ) + 0 = 2 from rfl) (pairFrames r).b (relativeFrames r).b = 1 := by
  apply coordinates_one
  intro j
  simp only [relativeFrames, pairFrames, Basis.map_apply, bettiH2,
    LinearEquiv.trans_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

lemma shift_deRham_coordinates :
    LinearMap.toMatrixOver s (pairFrames r).d (relativeFrames r).d
      (relativeCell.shiftD (show (2 : ℤ) + 0 = 2 from rfl)).toLinearMap = 1 := by
  apply coordinates_one
  intro j
  simp only [relativeFrames, pairFrames, Basis.map_apply, deRhamH2,
    LinearEquiv.trans_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

section
variable [Geo.Comparison]

lemma relative_period : (relativeFrames r).period = r.period := by
  have e := Frames.period_pull fromRelative r (relativeFrames r)
  rw [betti_coordinates, deRham_coordinates, Matrix.one_mul, Matrix.mul_one] at e
  exact Units.ext e.symm

lemma pair_period : (pairFrames r).period = r.period := by
  have e := Frames.period_shift (show (2 : ℤ) + 0 = 2 from rfl) (pairFrames r) (relativeFrames r)
  rw [shift_betti_coordinates, shift_deRham_coordinates, Matrix.one_mul, Matrix.mul_one] at e
  exact (Units.ext e).trans (relative_period r)

end

section
variable [ArchTheory]

lemma relative_system : (relativeFrames r).hsys = r.hsys := by
  refine RSys.ext (relative_period r) (funext fun j => ?_)
  have e := ((archRule_natural ⊤).pull .top fromRelative r (relativeFrames r)).comm j
  rw [betti_coordinates, Matrix.one_mul, Matrix.mul_one] at e
  exact Units.ext e.symm

theorem pair_system : (pairFrames r).hsys = r.hsys := by
  refine Eq.trans ?_ (relative_system r)
  refine RSys.ext ((pair_period r).trans (relative_period r).symm) (funext fun j => ?_)
  have e := ((archRule_natural ⊤).shift .top (show (2 : ℤ) + 0 = 2 from rfl)
    (pairFrames r) (relativeFrames r)).comm j
  rw [shift_betti_coordinates, Matrix.one_mul, Matrix.mul_one] at e
  exact Units.ext e

end
end Li2Project.Symmetric.Cellular
