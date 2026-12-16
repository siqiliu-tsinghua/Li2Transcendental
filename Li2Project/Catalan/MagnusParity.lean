module

public import Li2Project.Catalan.Magnus2
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
Transport of Δ in the seven coordinates with prefix γ₋.
All identities up to the last parity argument work over a general
commutative ring, with no division by 2.
-/

@[expose] public noncomputable section

namespace Li2Project.Magnus
open OAI.NumberTheory.Transcendence.Curves Series

variable {R : Type} [CommRing R]

theorem mem_J_sq {u : M R} : u ∈ J R ^ 2 ↔ u [] = 0 ∧ ∀ i, u [i] = 0 := by
  rw [J_sq]
  change u.OrderGE 2 ↔ _
  constructor
  · exact fun h => ⟨h [] (by simp), fun i => h [i] (by simp)⟩
  · rintro ⟨hc, hl⟩ (_ | ⟨i, _ | ⟨j, w⟩⟩) h
    · exact hc
    · exact hl i
    · simp at h

theorem mul_J_sq {u v : M R} (hu : u ∈ J R) (hv : v ∈ J R ^ 2) : u * v = 0 := by
  rw [J_sq] at hv
  have h : (u * v).OrderGE (1+2) := OrderGE.mul hu hv
  exact (orderGE_succ_iff _).mp h

theorem J_sq_mul {u v : M R} (hu : u ∈ J R ^ 2) (hv : v ∈ J R) : u * v = 0 := by
  rw [J_sq] at hu
  exact (orderGE_succ_iff _).mp (OrderGE.mul hu hv)

def skew (R : Type) [CommRing R] : M R := X false * X true - X true * X false

theorem skew_mem (a : R) : a • skew R ∈ J R ^ 2 :=
  mem_J_sq.mpr (by simp [skew, X_mul_X])

theorem bracket (u : M R) :
    X false * u - u * X false = u [true] • skew R := by
  apply ext
  · simp [skew, X_mul_X]
  · intro i; cases i <;> simp [mul_single, skew, X_mul_X]
  · intro i j; cases i <;> cases j <;> simp [mul_pair, skew, X_mul_X]

def ell (R : Type) [CommRing R] : M R := 1 + X false
def Δ (R : Type) [CommRing R] : M R := 1 + ell R

def conjugate (u : M R) : M R := (1 - u + u^2) * ell R * (1 + u)

theorem conjugate_sub {u : M R} (hu : u ∈ J R) :
    conjugate u - ell R = u [true] • skew R := by
  have ht : (1 + u) * conjugate u = ell R * (1 + u) := by
    rw [conjugate, ← mul_assoc, ← mul_assoc, (inverse_formula hu).1, one_mul]
  have he : (1 + u) * (conjugate u - ell R - u [true] • skew R) = 0 := by
    rw [mul_sub, mul_sub, ht, add_mul 1 u (_ • _), one_mul,
      mul_J_sq hu (skew_mem _), add_zero, ← bracket, ell]
    noncomm_ring
  have he' := congrArg ((1 - u + u^2) * ·) he
  rw [← mul_assoc, (inverse_formula hu).2, one_mul, mul_zero] at he'
  exact sub_eq_zero.mp he'

def step (H : M R) (v : R) : M R := H + H + v • skew R

theorem step_mem {H : M R} (hH : H ∈ J R ^ 2) (v : R) : step H v ∈ J R ^ 2 :=
  Submodule.add_mem _ (Submodule.add_mem _ hH hH) (skew_mem _)

theorem step_pair (H : M R) (v : R) :
    step H v [false,true] = 2 * H [false,true] + v := by
  simp [step, skew, X_mul_X, two_mul]

/-- Both terms in (6) are central in the augmentation ideal. -/
theorem transport_sub {H u : M R} (hH : H ∈ J R ^ 2) (hu : u ∈ J R) :
    (1 + H) * (1 + conjugate u) - Δ R = step H (u [true]) := by
  have hj : conjugate u - 1 ∈ J R := by
    rw [eq_add_of_sub_eq (conjugate_sub hu)]
    simp [mem_J, skew, X_mul_X, ell]
  have hz : H * conjugate u = H := by
    have h := J_sq_mul hH hj
    rwa [mul_sub, mul_one, sub_eq_zero] at h
  rw [add_mul, one_mul, mul_add, mul_one, hz, step, ← conjugate_sub hu, Δ]
  abel

theorem iterate_translation {A : Type} [AddCommGroup A] (g : A →+ A) (a b : A)
    (ha : g a - a = b) (hb : g b = b) (n : ℕ) :
    g^[n] a = a + n • b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_nsmul, hb, succ_nsmul,
      eq_add_of_sub_eq ha]
    abel

theorem magnus_parity_of_transport (g : M ℤ_[2] →ₗ[ℤ_[2]] M ℤ_[2])
    {H u : M ℤ_[2]} (hH : H ∈ J ℤ_[2] ^ 2) (hu : u ∈ J ℤ_[2])
    (hv : PadicInt.toZModPow 1 (u [true]) = 1)
    (hΔ : g (Δ ℤ_[2]) = (1 + H) * (1 + conjugate u))
    (hfix : ∀ z ∈ J ℤ_[2] ^ 2, g z = z) :
    let S := g (Δ ℤ_[2]) - Δ ℤ_[2]
    S = step H (u [true]) ∧ S ∈ J ℤ_[2] ^ 2 ∧
      PadicInt.toZModPow 1 (S [false,true]) = 1 ∧ S [false,true] ≠ 0 ∧
      g S - S = 0 ∧ ∀ n : ℕ, g^[n] (Δ ℤ_[2]) = Δ ℤ_[2] + n • S := by
  let S := g (Δ ℤ_[2]) - Δ ℤ_[2]
  have hs : S = step H (u [true]) := by unfold S; rw [ hΔ, transport_sub hH hu]
  have hj : S ∈ J ℤ_[2] ^ 2 := hs.symm ▸ step_mem hH (u [true])
  have ho : PadicInt.toZModPow 1 (S [false,true]) = 1 := by
    rw [hs, step_pair, map_add, map_mul, hv, map_ofNat]
    rw [show (2 : ZMod (2 ^ 1)) = 0 by decide, zero_mul, zero_add]
  refine ⟨hs, hj, ho, ?_, sub_eq_zero.mpr (hfix S hj), ?_⟩
  · intro h
    rw [h, map_zero] at ho
    exact (by decide : (0 : ZMod (2^1)) ≠ 1) ho
  · exact iterate_translation g.toAddMonoidHom _ S rfl (hfix S hj)

end Li2Project.Magnus
