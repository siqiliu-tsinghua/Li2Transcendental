module

public import Li2Project.Catalan.MagnusParity

/-!
The two-parameter action in the γ₋ basis, defined integrally.
Its displacement is square-zero. Scalar extension needs no topology.
-/

@[expose] public noncomputable section

namespace Li2Project.Magnus
open OAI.NumberTheory.Transcendence Curves

variable {R S : Type} [CommRing R] [CommRing S]

def offset (r s : R) (u : M R) : R := u [] * r + u [false] * s

def shear (r s : R) : M R →ₗ[R] M R where
  toFun u := u + offset r s u • skew R
  map_add' u v := by
    simp only [offset, Series.add_apply, add_mul, add_smul]
    abel
  map_smul' a u := by
    simp [offset, smul_add, smul_smul, mul_add, mul_assoc]

theorem shear_apply (r s : R) (u : M R) :
    shear r s u = u + offset r s u • skew R := rfl

theorem shear_fixed (r s : R) {v : M R} (hv : v ∈ J R ^ 2) : shear r s v = v := by
  have e := mem_J_sq.mp hv
  simp [shear_apply, offset, e.1, e.2]

theorem shear_delta (r s : R) :
    shear r s (Δ R) - Δ R = (2 * r + s) • skew R := by
  simp [shear_apply, offset, Δ, ell, two_mul, add_mul]

theorem shear_add (r s a b : R) (v : M R) :
    shear r s (shear a b v) = shear (r + a) (s + b) v := by
  rw [shear_apply a, map_add, shear_fixed _ _ (skew_mem _), shear_apply, shear_apply,
    add_assoc, ← add_smul]
  simp only [offset, mul_add]
  congr 2
  ring

@[simp] theorem shear_zero (v : M R) : shear (0 : R) 0 v = v := by simp [shear_apply, offset]

theorem shear_iterate (r s : R) (n : ℕ) (v : M R) :
    (shear r s)^[n] v = shear (n * r) (n * s) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, shear_add, Nat.cast_succ, add_mul, add_mul,
      one_mul, one_mul, add_comm r, add_comm s]

theorem map_skew (f : R →+* S) : Series.map f (skew R) = skew S := by
  simp [skew, X_mul_X]

theorem map_shear (f : R →+* S) (r s : R) (v : M R) :
    Series.map f (shear r s v) = shear (f r) (f s) (Series.map f v) := by
  simp only [shear_apply, offset, map_add, Series.map_apply]
  congr 1
  apply ext
  · simp [skew, X_mul_X]
  · intro i; simp [skew, X_mul_X]
  · intro i j; simp [Series.map_apply, Series.smul_apply, smul_eq_mul, map_mul, skew, X_mul_X]

theorem shear_transport (r s : R) :
    shear r s (Δ R) =
      (1 + r • skew R) * (1 + conjugate (s • Series.X true : M R)) := by
  have hu : s • Series.X true ∈ J R := mem_J.mpr (by simp)
  rw [← sub_add_cancel (shear r s (Δ R)) (Δ R),
    ← sub_add_cancel ((1 + r • skew R) * (1 + conjugate (s • Series.X true : M R))) (Δ R)]
  rw [shear_delta, transport_sub (skew_mem r) hu]
  simp [step, two_mul, add_smul]

end Li2Project.Magnus
