module

public import Li2Project.Arithmetic.Wedge

/-! The three elementary transformations reversing the rational symbol. -/

public section

namespace Li2Project

theorem liSymbol_complement (q : ℚ) : liSymbol (1-q) = -liSymbol q := by
  rw [liSymbol_eq_wedge, liSymbol_eq_wedge, sub_sub_cancel, vWedge_swap]

theorem liSymbol_inv (q : ℚ) : liSymbol q⁻¹ = -liSymbol q := by
  by_cases h0 : q = 0
  · simp [h0]
  by_cases h : q = 1
  · simp [h]
  have he : 1 - q⁻¹ = -(1-q) * q⁻¹ := by field_simp; ring
  have ha : -(1-q) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h))
  funext u
  simp only [liSymbol_eq_wedge, vWedge, he, vp_mul _ ha (inv_ne_zero h0),
    vp_inv, vp_neg, Pi.neg_apply, Int.cast_add, Int.cast_neg]
  ring

theorem liSymbol_landen (q : ℚ) : liSymbol (q/(q-1)) = -liSymbol q := by
  by_cases h0 : q = 0
  · simp [h0]
  by_cases h : q = 1
  · simp [h]
  have hn := sub_ne_zero.mpr h
  have hn' := sub_ne_zero.mpr (Ne.symm h)
  have he : 1 - q/(q-1) = (1-q)⁻¹ := by field_simp; ring
  have hg : q/(q-1) = q * (-(1-q))⁻¹ := by rw [div_eq_mul_inv, neg_sub]
  funext u
  simp only [liSymbol_eq_wedge, vWedge, he, Pi.neg_apply]
  simp only [hg, vp_mul _ h0 (inv_ne_zero (neg_ne_zero.mpr hn')),
    vp_inv, vp_neg, Int.cast_add, Int.cast_neg]
  ring

end Li2Project
