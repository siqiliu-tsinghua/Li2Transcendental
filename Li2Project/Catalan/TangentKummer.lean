module

public import Li2Project.Catalan.Tangential

/-!
The two Kummer towers at the rational tangent (0,1). An entry of a
traverse determines compatible maps on all finite root fibres. We compute
the difference between a map and its Galois conjugate on each fibre.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric
open OAI.NumberTheory.Transcendence Curves Schanuel.Kummer Complex

/-- Values of z and 1−z at −i. At the tangent their normalized values are both 1. -/
def startUnit (i : Bool) : ℂ := if i then 1 + I else -I

def rootRatio (V : Words ℂ Bool) (i : Bool) (n : ℕ) := exp (V [i] / 2^n)

def tangentShift (σ : Gal(ℂ/ℚ)) (V : Words ℂ Bool) (i : Bool) : ℤ_[2] :=
  shift σ (V [i]) (V [i])

namespace ToZero
variable {V : Words ℂ Bool} (h : ToZero V) {σ : Gal(ℂ/ℚ)}
include h

theorem exp_unit (i : Bool) : exp (V [i]) = (startUnit i)⁻¹ := by
  cases i
  · simp [exp_origin_A h.1, startUnit]
  · exact exp_origin_B h.1

theorem maps_fibre (i : Bool) (n : ℕ) {w : ℂ} (hw : w ^ (2^n : ℕ) = startUnit i) :
    (w * rootRatio V i n) ^ (2^n : ℕ) = 1 := by
  have hn : startUnit i ≠ 0 := by cases i; exact neg_ne_zero.mpr I_ne_zero; exact one_add_I_ne
  rw [rootRatio, mul_pow, hw, exp_div_pow_two, h.exp_unit, mul_inv_cancel₀ hn]

omit h in
theorem ratio_compatible (i : Bool) (n : ℕ) :
    rootRatio V i (n+1) ^ 2 = rootRatio V i n := by
  rw [rootRatio, rootRatio, ← exp_nat_mul, Nat.cast_ofNat, pow_succ (2 : ℂ) n]
  congr 1
  field_simp

theorem exp_fixed (hs : KummerChoice σ) (i : Bool) : σ (exp (V [i])) = exp (V [i]) := by
  rw [h.exp_unit, map_inv₀]
  cases i <;> simp [startUnit, hs.fixes_I]

/-- On roots, composing the conjugated forward map with the original
inverse multiplies by precisely the indicated root of unity. -/
theorem displacement (hs : KummerChoice σ) (i : Bool) (n : ℕ) (w : ℂ) :
    σ (σ.symm w * rootRatio V i n) / rootRatio V i n =
      w * tateChar (2^n) (PadicInt.toZModPow n (tangentShift σ V i)) := by
  rw [map_mul, AlgEquiv.apply_symm_apply, rootRatio, shift_spec (h.exp_fixed hs i), tangentShift]
  field_simp

theorem shift_zero (hs : KummerChoice σ) : tangentShift σ V false = 0 := by
  apply hs.shift_torsion (by decide : 4 ≠ 0)
  rw [exp_origin_A h.1, show 4 = 2 * 2 by rfl, pow_mul, I_sq]
  norm_num

theorem shift_one : tangentShift σ V true = shift σ (logB (-I)) (logB (-I)) := by
  rw [tangentShift,h.normalized]

theorem odd (hs : KummerChoice σ) :
    PadicInt.toZModPow 1 (tangentShift σ V true) = 1 := by
  rw [h.shift_one]
  exact hs.logB_odd

theorem swap (hs : KummerChoice σ) {w : ℂ} (hw : w^2 = 1 + I) :
    σ (σ.symm w * rootRatio V true 1) / rootRatio V true 1 = -w := by
  have he : σ.symm w = -w := σ.injective (by rw [AlgEquiv.apply_symm_apply,
    map_neg, hs.swap hw, neg_neg])
  have ht : σ (w * rootRatio V true 1) = w * rootRatio V true 1 :=
    hs.roots (by decide : 2^1 ≠ 0) (h.maps_fibre true 1 (by simpa [startUnit] using hw))
  rw [he, neg_mul, map_neg, ht, neg_div, rootRatio, mul_div_cancel_right₀ _ (exp_ne_zero _)]

end ToZero
end Li2Project.Symmetric
