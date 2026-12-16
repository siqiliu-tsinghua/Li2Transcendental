module

public import Li2Project.Catalan.KummerAutomorphism
public import Li2Project.Analysis.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Kummer.Grading

/-!
Evaluate the actual two-adic Kummer displacement from the upstream root covers.
The same σ fixes the endpoints, has trivial cyclotomic character, gives exactly
zero on both endpoint ratios, and has odd displacement on the radial transport
of the second unit to zero.
-/

public noncomputable section

namespace Li2Project.Symmetric
open OAI.NumberTheory.Transcendence
open Schanuel.Kummer Complex

theorem endpoint_ratio_A : I / (-I) = -1 := by
  rw [div_neg, div_self I_ne_zero]

theorem one_add_I_ne : 1 + I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

theorem endpoint_ratio_B : (1 - I) / (1 + I) = -I := by
  rw [div_eq_iff one_add_I_ne]
  linear_combination I_sq

theorem exp_div_pow_two (z : ℂ) (n : ℕ) :
    exp (z / 2 ^ n) ^ (2 ^ n : ℕ) = exp z := by
  rw [← exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ (pow_ne_zero n (by norm_num))]

namespace KummerChoice
variable {σ : Gal(ℂ/ℚ)} (h : KummerChoice σ)
include h

theorem cyclotomic : χ σ = 1 := by
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have he := χ_spec σ n 1
  have hf : σ (tateChar (2^n) 1) = tateChar (2^n) 1 :=
    h.roots (NeZero.ne (2^n : ℕ)) (by exact_mod_cast tateChar_pow (1 : ZMod (2^n)))
  rw [hf, mul_one] at he
  rw [Units.val_one, map_one]
  exact injective_tateChar _ (Subtype.ext he.symm)

theorem shift_torsion {z : ℂ} {m : ℕ} (hm : m ≠ 0) (hz : (exp z)^m = 1) :
    shift σ z z = 0 := by
  apply shift_eq (h.roots hm hz)
  intro n
  have hf := h.roots (mul_ne_zero (NeZero.ne (2^n : ℕ)) hm)
    (z := exp (z / 2 ^ n)) (by rw [pow_mul, exp_div_pow_two, hz])
  simp [hf]

theorem shift_A {z : ℂ} (hz : exp z = I / (-I)) : shift σ z z = 0 :=
  h.shift_torsion (by decide : 2 ≠ 0) (by rw [hz, endpoint_ratio_A]; norm_num)

theorem shift_B {z : ℂ} (hz : exp z = (1 - I) / (1 + I)) : shift σ z z = 0 :=
  h.shift_torsion (by decide : 4 ≠ 0) (by
    rw [hz, endpoint_ratio_B, show 4 = 2 * 2 by rfl, pow_mul, neg_sq, I_sq]; norm_num)

theorem shift_odd {z : ℂ} (hz : exp z = 1 + I) :
    PadicInt.toZModPow 1 (shift σ z z) = 1 := by
  have hs := h.swap (w := exp (z / 2^1)) (by
    simpa using (exp_div_pow_two z 1).trans hz)
  have ht := shift_spec (show σ (exp z) = exp z by rw [hz, map_add, map_one, h.fixes_I]) 1
  by_contra he
  have e0 : PadicInt.toZModPow 1 (shift σ z z) = 0 := by
    exact (show ∀ a : ZMod (2^1), a ≠ 1 → a = 0 by decide) _ he
  rw [hs, e0] at ht
  simp at ht
  apply exp_ne_zero (z / 2)
  linear_combination -ht / 2

theorem radial_odd {z : ℂ} (hz : exp z = (1 + I)⁻¹) :
    PadicInt.toZModPow 1 (shift σ z z) = 1 := by
  have he : exp (-z) = 1 + I := by rw [exp_neg, hz, inv_inv]
  have hf := h.shift_odd he
  rw [shift_neg (show σ (exp z) = exp z by
    rw [hz, map_inv₀, map_add, map_one, h.fixes_I]), map_neg] at hf
  exact (show ∀ a : ZMod (2^1), -a = 1 → a = 1 by decide) _ hf

theorem logB_odd : PadicInt.toZModPow 1 (shift σ (logB (-I)) (logB (-I))) = 1 := by
  apply h.radial_odd
  rw [logB, sub_neg_eq_add, exp_neg, exp_log one_add_I_ne]

end KummerChoice
end Li2Project.Symmetric
