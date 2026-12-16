module

public import OAI.NumberTheory.Transcendence.Fields.TopAuto
public import Mathlib.NumberTheory.Real.Irrational

/-!
A single automorphism for all the Kummer covers. An automorphism ρ moving
√2 sends the real fourth root of 2 to an imaginary fourth root. The
commutator with complex conjugation therefore negates the real fourth
root. Conjugation acts by inversion on every root of unity, so the
commutator fixes even the full cyclotomic extension.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric
open OAI.NumberTheory.Transcendence
open Complex
open scoped ComplexConjugate

def K₂ : IntermediateField ℚ qbar :=
  IntermediateField.adjoin ℚ {z : qbar | ∃ n : ℕ, z ^ (2 ^ n) = 1}

def fourthRoot : ℂ := (Real.sqrt (Real.sqrt 2) : ℝ)

theorem fourthRoot_sq : fourthRoot ^ 2 = (Real.sqrt 2 : ℂ) := by
  rw [fourthRoot, ← ofReal_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]

theorem fourthRoot_four : fourthRoot ^ 4 = 2 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, fourthRoot_sq, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem fourthRoot_ne_zero : fourthRoot ≠ 0 := by
  intro h
  have := fourthRoot_four
  norm_num [h] at this

private theorem exists_move_sqrt_two :
    ∃ ρ : Gal(ℂ/ℚ), ρ (Real.sqrt 2) = -(Real.sqrt 2 : ℂ) := by
  have hn : ¬∀ ρ : Gal(ℂ/ℚ), ρ (Real.sqrt 2) = (Real.sqrt 2 : ℂ) := by
    intro h
    obtain ⟨q, hq⟩ := (Fields.fixed_iff ℚ _).mp h
    apply irrational_sqrt_two.ne_rat q
    apply Complex.ofReal_injective
    simpa using hq.symm
  obtain ⟨ρ, hρ⟩ := not_forall.mp hn
  refine ⟨ρ, (sq_eq_sq_iff_eq_or_eq_neg.mp ?_).resolve_left hρ⟩
  rw [← map_pow, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num [map_ofNat]

private theorem conj_fourth_image {ρ : Gal(ℂ/ℚ)}
    (hρ : ρ (Real.sqrt 2) = -(Real.sqrt 2 : ℂ)) :
    conj (ρ fourthRoot) = -ρ fourthRoot := by
  have he : (ρ fourthRoot)^2 = (I * fourthRoot)^2 := by
    rw [← map_pow, mul_pow, I_sq, fourthRoot_sq, hρ, neg_one_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h <;>
    rw [h] <;> simp [fourthRoot]

/-- The commutator ρ⁻¹ c ρ c with complex conjugation c. -/
def conjugationCommutator (ρ : Gal(ℂ/ℚ)) : Gal(ℂ/ℚ) :=
  let c := conjAe.restrictScalars ℚ
  ((c.trans ρ).trans c).trans ρ.symm

theorem comm_fixes_roots (ρ : Gal(ℂ/ℚ)) {z : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hz : z^n = 1) : conjugationCommutator ρ z = z := by
  have hρ : (ρ z)^n = 1 := by rw [← map_pow, hz, map_one]
  change ρ.symm (conj (ρ (conj z))) = z
  rw [← inv_eq_conj (norm_eq_one_of_pow_eq_one hz hn), map_inv₀, map_inv₀,
    ← inv_eq_conj (norm_eq_one_of_pow_eq_one hρ hn), inv_inv, AlgEquiv.symm_apply_apply]

structure KummerChoice (σ : Gal(ℂ/ℚ)) : Prop where
  roots : ∀ {z : ℂ} {n : ℕ}, n ≠ 0 → z ^ n = 1 → σ z = z
  negate : σ fourthRoot = -fourthRoot

theorem exists_kummerChoice : ∃ σ : Gal(ℂ/ℚ), KummerChoice σ := by
  obtain ⟨ρ, hρ⟩ := exists_move_sqrt_two
  refine ⟨conjugationCommutator ρ, fun hn hz => comm_fixes_roots ρ hn hz, ?_⟩
  change ρ.symm (conj (ρ (conj fourthRoot))) = -fourthRoot
  rw [show conj fourthRoot = fourthRoot from conj_ofReal _, conj_fourth_image hρ,
    map_neg, AlgEquiv.symm_apply_apply]

namespace KummerChoice
variable {σ : Gal(ℂ/ℚ)} (h : KummerChoice σ)
include h

theorem fixes_K₂ : galRes σ ∈ K₂.fixingSubgroup := by
  apply (IntermediateField.mem_fixingSubgroup_iff ..).mpr
  intro z hz
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨n, hn⟩ := hz
    apply Subtype.ext
    rw [coe_galRes]
    exact h.roots (pow_ne_zero n (by norm_num : (2 : ℕ) ≠ 0)) (by exact_mod_cast hn)
  | algebraMap q => exact (galRes σ).commutes q
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]

theorem fixes_I : σ I = I := h.roots (by decide : 4 ≠ 0) (by
  rw [show 4 = 2 * 2 by rfl, pow_mul, I_sq]; norm_num)

theorem fixes_negI : σ (-I) = -I := by rw [map_neg, h.fixes_I]

theorem fixes_root_minus_one {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : z ^ n = -1) :
    σ z = z := h.roots (mul_ne_zero hn (by decide : (2 : ℕ) ≠ 0)) (by
  rw [pow_mul, hz]; norm_num)

theorem fixes_root_minus_I {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : z ^ n = -I) :
    σ z = z := h.fixes_root_minus_one (mul_ne_zero hn (by decide : (2 : ℕ) ≠ 0)) (by
  rw [pow_mul, hz, neg_sq, I_sq])

/-- For either square root w, w / ⁴√2 is a sixteenth root of unity. -/
theorem swap {w : ℂ} (hw : w ^ 2 = 1 + I) : σ w = -w := by
  have he : (w / fourthRoot) ^ 4 = I := by
    rw [div_pow, fourthRoot_four, show w ^ 4 = (w ^ 2) ^ 2 from pow_mul w 2 2, hw]
    linear_combination I_sq / 2
  have ht : σ (w / fourthRoot) = w / fourthRoot :=
    h.roots (by decide : 4 * 4 ≠ 0) (by
      rw [pow_mul, he, show 4 = 2 * 2 by rfl, pow_mul, I_sq]; norm_num)
  rw [map_div₀, h.negate, div_neg, ← neg_div, div_left_inj' fourthRoot_ne_zero] at ht
  exact neg_eq_iff_eq_neg.mp ht

end KummerChoice
end Li2Project.Symmetric
