module

public import Li2Project.Catalan.TateSum
public import Mathlib.RingTheory.Nilpotent.Exp

/-!
The full eight-dimensional unipotent action. The family of shears
is defined integrally. After extending scalars, its logarithm has
square zero and the polynomial exponential recovers the action.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Arithmetic
open OAI.NumberTheory.Transcendence Curves Matrix
open Etale Magnus

variable {R S : Type} [CommRing R] [CommRing S]

def integralShear (r s : R) : Matrix Total Total R :=
  fromBlocks (Series.toMatrix (shear r s)) 0 0 1

theorem map_integralShear (f : R →+* S) (r s : R) :
    (integralShear r s).map f = integralShear (f r) (f s) := by
  ext (i|⟨⟩) (j|⟨⟩)
  · change f (Series.toMatrix (shear r s) i j) = Series.toMatrix (shear (f r) (f s)) i j
    rw [Series.toMatrix_apply, Series.toMatrix_apply, ← Series.map_apply, map_shear, Series.map_W]
  all_goals simp [integralShear]

theorem integralShear_zero : integralShear (0 : R) 0 = 1 := by
  have e : shear (0 : R) 0 = LinearMap.id := LinearMap.ext shear_zero
  rw [integralShear, e, Series.toMatrix_id, fromBlocks_one]

theorem integralShear_add (r s a b : R) :
    integralShear (r+a) (s+b) = integralShear r s * integralShear a b := by
  have e : shear (r+a) (s+b) = (shear r s).comp (shear a b) :=
    LinearMap.ext fun v => (shear_add r s a b v).symm
  simp [integralShear, e, Series.toMatrix_comp, fromBlocks_multiply]

theorem integralShear_line (r s t : R) :
    integralShear (t*r) (t*s) = 1 + t • (integralShear r s - 1) := by
  let N := shear r s - LinearMap.id
  have e : shear (t*r) (t*s) = LinearMap.id + t • N := by
    apply LinearMap.ext
    intro v
    simp only [N, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, shear_apply, add_sub_cancel_left, smul_smul, offset]
    congr 2
    ring
  have en : integralShear r s - 1 =
      fromBlocks (Series.toMatrix N) 0 0 (0 : Matrix Unit Unit R) := by
    rw [sub_eq_iff_eq_add, ← fromBlocks_one (l := Index) (m := Unit), fromBlocks_add,
      integralShear]
    simp [N]
  rw [en, fromBlocks_smul, ← fromBlocks_one (l := Index) (m := Unit), fromBlocks_add,
    integralShear, e, map_add, map_smul, Series.toMatrix_id]
  simp

theorem integralShear_sq (r s : R) : (integralShear r s - 1) ^ 2 = 0 := by
  have h := integralShear_line r s (1+1)
  rw [add_mul, add_mul, one_mul, one_mul, integralShear_add, add_smul, one_smul] at h
  rw [pow_two, sub_mul, mul_sub, one_mul, mul_one, h]
  abel

variable [FreeLine] [ProGalois] (σ : Gal(ℂ/ℚ))

theorem totalG_integral :
    totalG σ 1 = (integralShear (baseShift σ) (radialShift σ)).map emb := by
  rw [map_integralShear]
  simp [totalG, integralShear, complexAction]

/-- The finite logarithm for nilpotency index at most two. -/
def logG := totalG σ 1 - 1

theorem logG_sq : logG σ ^ 2 = 0 := by
  rw [logG,totalG_integral,map_integralShear,integralShear_sq]

theorem totalG_line (t : ℂ) : totalG σ t = 1 + t • logG σ := by
  rw [logG,totalG_integral,map_integralShear,← integralShear_line]
  rfl

theorem totalG_exp (t : ℂ) : totalG σ t = IsNilpotent.exp (t • logG σ) := by
  have e : (t • logG σ) ^ 2 = 0 := by rw [smul_pow, logG_sq, smul_zero]
  rw [totalG_line, IsNilpotent.exp_eq_sum e]
  simp [Finset.sum_range_succ]

theorem totalG_mul_inv (t : ℂ) : totalG σ t * totalG σ (-t) = 1 := by
  rw [← totalG_add, add_neg_cancel, totalG_zero]

theorem totalG_inv (t : ℂ) : (totalG σ t)⁻¹ = totalG σ (-t) :=
  inv_eq_right_inv (totalG_mul_inv σ t)

def GLline (t : ℂ) : GL Total ℂ :=
  ⟨totalG σ t, totalG σ (-t), totalG_mul_inv σ t, by rw [← totalG_add, neg_add_cancel, totalG_zero]⟩

@[simp] theorem GLline_val (t : ℂ) : (GLline σ t).val = totalG σ t := rfl

@[simp] theorem GLline_zero : GLline σ 0 = 1 := Units.ext (totalG_zero σ)

theorem GLline_pow (n : ℕ) : GLline σ 1 ^ n = GLline σ n := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, GLline_val, GLline_val, totalG_pow]

end Li2Project.Symmetric.Arithmetic
