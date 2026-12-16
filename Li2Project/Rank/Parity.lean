module

public import Li2Project.Rank.Frame
public import OAI.NumberTheory.Transcendence.Groups.Lie.Nil

/-! In a real frame the sign of the grading conjugates the single-valued
operator to its inverse. Its logarithm vanishes on even steps. -/

public noncomputable section

namespace Li2Project.Rank
open OAI.NumberTheory.Transcendence Curves Curves.Series Curves.Tangent MixedTate Groups
open Matrix Period
open scoped ComplexConjugate

theorem even_log {n : Type} [DecidableEq n] [Fintype n] (P : TMatrix n)
    (real : GeneralLinearGroup.map (starRingEnd ℂ) P.P = P.P * gradeUnit P.deg (-1))
    {i j} (hi : P.deg i = 2) (hj : P.deg j = 0) : P.logSV i j = 0 := by
  let S := gradeUnit P.deg (-1 : ℂˣ)
  have invS : S⁻¹ = S := by simp [S, ← map_inv]
  have hs : P.svGL = P.P * S * P.P⁻¹ * S := by
    have he : P.svGL =
        P.P * (GeneralLinearGroup.map (starRingEnd ℂ) P.P)⁻¹ * S := by
      rw [← map_inv]
      exact Units.ext rfl
    rw [he, real, _root_.mul_inv_rev, ← _root_.mul_assoc]
    change P.P * S⁻¹ * P.P⁻¹ * S = _
    rw [invS]
  have hc : S * P.svGL * S⁻¹ = P.svGL⁻¹ := by
    rw [hs, _root_.mul_assoc S _ S⁻¹, mul_inv_cancel_right]
    simp only [_root_.mul_inv_rev, invS, inv_inv, _root_.mul_assoc]
  have e := congrArg nilLog hc
  rw [nilLog_conj, nilLog_inv P.isUnip_svGL, invS] at e
  have h := congrArg (fun m : Matrix n n ℂ => m i j) e
  change (S.val * P.logSV * S.val) i j = (-P.logSV) i j at h
  simp [S, gradeUnit_val, mul_diagonal, diagonal_mul, hi, hj] at h
  linear_combination h / 2

variable {s t : ℚ} (hs : s ∈ Set.Ioo (0 : ℚ) 1) (ht : t ∈ Set.Ioo (0 : ℚ) 1)
include hs

private theorem tip_real (i j : Bool) : conj (toTip s i [j]) = toTip s i [j] := by
  have hr : right s [true] = Real.log (1 - (s : ℝ)) := by
    rw [right, backward, frame_letter _ _ (clear.slit_one (real_mem hs))]
    simp [poles]
  cases i <;> cases j <;> simp [toTip, left_zero hs, left_one hs, right_zero hs,
    hr, lp_real hs.1, lp_real (sub_pos.mpr hs.2)]

include ht

private theorem along_real_one (i : Bool) : conj (along s t [i]) = along s t [i] := by
  cases i <;> simp only [along_zero hs ht, along_one hs ht, map_sub, lp_real hs.1, lp_real ht.1,
    lp_real (sub_pos.mpr hs.2), lp_real (sub_pos.mpr ht.2)]

private theorem along_real_two (i j : Bool) :
    conj (along s t [i,j]) = along s t [i,j] := by
  have m : conj (along s t [false,true]) = along s t [false,true] := by
    simp only [along_ab hs ht, map_sub, map_mul, li_real hs.2, li_real ht.2,
      lp_real hs.1, lp_real ht.1, lp_real (sub_pos.mpr hs.2)]
  have h : along s t [i,j] + along s t [j,i] = along s t [i] * along s t [j] := by
    simpa [shuffleSum_cons_cons] using (along_mem hs ht).shuffle.shuffle [i] [j]
  have hc := congrArg (starRingEnd ℂ) h
  rw [map_add, map_mul, along_real_one hs ht, along_real_one hs ht, ← h] at hc
  cases i <;> cases j
  · linear_combination hc / 2
  · exact m
  · rw [m] at hc
    exact add_right_cancel hc
  · linear_combination hc / 2

theorem frame_real :
    GeneralLinearGroup.map (starRingEnd ℂ) (frame hs ht).P =
      (frame hs ht).P * gradeUnit (frame hs ht).deg (-1) := by
  apply Units.ext
  ext i j
  change conj ((frame hs ht).P.val i j) =
    ((frame hs ht).P.val * (gradeUnit (frame hs ht).deg (-1 : ℂˣ)).val) i j
  rw [gradeUnit_val, mul_diagonal, frame_deg, frame_apply]
  rcases i with ⟨u,hu⟩
  rcases j with ⟨v,hv⟩
  change conj (column s t v u) = column s t v u * ((-1 : ℂˣ) ^ (v.length : ℤ)).val
  by_cases h : u.length ≤ v.length
  · rw [column_triangle hs ht _ _ hv h]
    split
    · subst u
      rw [map_pow, conj_tatePeriod, neg_eq_neg_one_mul tatePeriod, mul_pow]
      simp [mul_comm]
    · simp
  rcases v with _ | ⟨b, _ | ⟨c, v⟩⟩
  · rcases u with _ | ⟨i, _ | ⟨j, _ | ⟨k, u⟩⟩⟩
    · simp at h
    · simp [column, along_real_one hs ht]
    · simp [column, along_real_two hs ht]
    · simp at hu
  · rcases u with _ | ⟨i, _ | ⟨j, _ | ⟨k, u⟩⟩⟩
    · simp at h
    · simp at h
    · simp [column, loop_two hs ht, conj_tatePeriod, apply_ite (starRingEnd ℂ),
        tip_real hs, along_real_one hs ht]
    · simp at hu
  · have : u.length ≤ 2 := hu
    simp only [List.length_cons] at h
    omega

theorem frame_high (b) : (frame hs ht).logSV (row b) emptyW = 0 :=
  even_log _ (frame_real hs ht) rfl rfl

end Li2Project.Rank
