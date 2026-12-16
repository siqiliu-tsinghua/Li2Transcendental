module

public import Li2Project.Orbit.Blocks
public import Li2Project.Catalan.Series
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod

/-! The conjugation test at i from §4.3. Conjugation is entrywise, with
no transpose. The nilpotent part acts on the left of the period block. -/

@[expose] public noncomputable section

namespace Li2Project.Imaginary
open OAI.NumberTheory.Transcendence Complex Matrix UT3
open scoped ComplexConjugate

local notation "τ" => tatePeriod
local notation "B" => logB I
local notation "L" => li2 I

theorem logI : log I = τ / 4 := by
  rw [log_I,tatePeriod]
  ring

theorem conj_tau : conj τ = -τ := by
  simp [tatePeriod,map_ofNat]

theorem conj_L : conj L = li2 (-I) := by
  rw [← li2_conj_off_cut (z := I) (by simp [OffCut]),conj_I]

def P := period τ (log I) B L

def H := P * weight 2 * P⁻¹

def U := H.map conj * H⁻¹

def shiftB := -(conj B + B) / 2

def shiftL := 3 * (conj L - L) / 4

theorem shiftL_eq : shiftL = -(3/2) * I * catalan := by
  rw [shiftL,conj_L,← neg_sub,li2_I_sub_negI]
  ring

theorem shiftL_ne : shiftL ≠ 0 := by
  rw [shiftL_eq]
  exact mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
    (Complex.ofReal_ne_zero.mpr catalan_ne_zero)

theorem P_unit : IsUnit P.det := by
  simp [P, period, det_fin_three, tatePeriod_ne_zero]

private theorem H_block :
    H = upper3 2 4 (B/τ) (1/2) ((3*L-τ/4*B)/τ^2) := by
  have ht := tatePeriod_ne_zero
  let h := upper3 2 4 (B/τ) (1/2) ((3*L-τ/4*B)/τ^2)
  have he : P * weight 2 = h * P := by
    simp only [h, P, period, logI, weight, upper3_mul, mul_zero, add_zero, zero_add]
    congr 1 <;> field_simp <;> ring
  rw [H,he,Matrix.mul_assoc,Matrix.mul_nonsing_inv P P_unit,mul_one]

theorem H_eq :
    H = !![1, B/τ, (3*L-τ/4*B)/τ^2; 0,2,1/2; 0,0,4] := H_block

theorem H_unit : IsUnit H.det := by
  rw [H_eq]
  norm_num [det_fin_three]

def shear : UT3 ℂ := ⟨shiftB/τ,0,(shiftL-shiftB*(τ/4))/τ^2⟩

theorem U_eq : U = shear.matrix := by
  have ht := tatePeriod_ne_zero
  have he : H.map conj = shear.matrix * H := by
    rw [H_block]
    simp only [map_upper3, shear, shiftB, shiftL, matrix, upper3_mul, map_ofNat, map_div₀,
      map_one, map_mul, map_pow, map_sub, conj_tau, one_mul, zero_mul, add_zero]
    congr 1 <;> field_simp <;> ring
  rw [U,he,Matrix.mul_assoc,Matrix.mul_nonsing_inv H H_unit,mul_one]

theorem nilpotent : (U-1)^2 = 0 := by
  rw [U_eq, pow_two, sub_mul, mul_sub, one_mul, mul_one, ← matrix_mul, sub_eq_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, mul_def, matrix]

theorem power (n : ℕ) :
    U ^ n * P = period τ (log I) (B + n * shiftB) (L + n * shiftL) := by
  have ht := tatePeriod_ne_zero
  rw [U_eq,← matrix_pow,pow_coords]
  simp only [P, period, logI, shear, matrix, upper3_mul, one_mul, mul_zero, zero_mul, add_zero]
  congr 1 <;> field_simp
  ring

theorem displacement :
    ((U - 1) * P) 0 2 = 3 * (conj L - L) / 4 ∧ ((U - 1) * P) 0 2 ≠ 0 := by
  have he : ((U-1) * P) 0 2 = shiftL := by
    rw [sub_mul,one_mul,← pow_one U,power]
    simp [period, P]
  exact ⟨he,he.symm ▸ shiftL_ne⟩

theorem injective : Function.Injective fun n : ℕ => (U^n * P) 0 2 := by
  intro n m e
  simp only [power] at e
  change L + n * shiftL = L + m * shiftL at e
  exact Nat.cast_injective (mul_right_cancel₀ shiftL_ne (add_left_cancel e))

/-- In dimension one the same conjugation word acts trivially. -/
theorem fixed_tate :
    let h := τ * 2 * τ⁻¹
    conj h * h⁻¹ = 1 := by
  have e : τ * 2 * τ⁻¹ = 2 := by
    have ht := tatePeriod_ne_zero
    field_simp
  norm_num [e,map_ofNat]

end Li2Project.Imaginary
