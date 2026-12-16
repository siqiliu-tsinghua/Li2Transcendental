module

public import Li2Project.Analysis.Landen
public import Li2Project.Analysis.Branch
public import Li2Project.Arithmetic.Symmetries
public import Li2Project.Conditional.Symbol
public import Li2Project.Rank.Alternating

/-! Transfer the functional from the unit interval to the two boundary
values at all rational points, including 0 and 1. -/

public noncomputable section

namespace Li2Project.Rank
open OAI.NumberTheory.Transcendence Set

variable {D : CDer} {q : ℚ}

theorem Fixes.landen (h : Fixes D) (hq : q < 0) :
    D (li2 (q : ℂ)) = -D (li2 ((q/(q-1) : ℚ) : ℂ)) := by
  have hq' : OffCut (q : ℂ) := by
    intro _
    simp only [Complex.ratCast_re]
    exact_mod_cast hq.trans zero_lt_one
  have h1 : Complex.log (1 - (q : ℂ)) ∈ D.constField := by
    rw [CDer.mem_constField]
    simpa [lp] using h.log (1-q)
  have h2 : D (Complex.log (1 - (q : ℂ))^2/2) = 0 :=
    D.constField.div_mem (D.constField.pow_mem h1 2) (deriv_two D)
  have e := congrArg D (li2_landen hq')
  rw [map_add, map_neg, h2, neg_zero] at e
  rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one]
  exact eq_neg_of_add_eq_zero_left e

theorem Fixes.inversion (h : Fixes D) (hq : 1 < q) :
    D (li2 (q : ℂ)) = -D (li2 ((q⁻¹ : ℚ) : ℂ)) := by
  have e := li2_cut_inversion (x := (q : ℝ)) (by exact_mod_cast hq)
  rw [Complex.ofReal_ratCast] at e
  have h1 : Complex.log (q : ℂ) + piC * Complex.I ∈ D.constField :=
    D.constField.add_mem (h.log q) (D.constField.mul_mem h.pi (deriv_I D))
  have h2 : D ((Complex.log (q : ℂ) + piC * Complex.I)^2/2) = 0 :=
    D.constField.div_mem (D.constField.pow_mem h1 2) (deriv_two D)
  rw [e, map_sub, map_sub, map_neg, h2, h.sixth, Rat.cast_inv, neg_zero, sub_zero, zero_sub]

theorem Fixes.branch (h : Fixes D) (b : Bool) (q : ℚ) :
    D (ratValue b q) = D (li2 (q : ℂ)) := by
  cases b
  · rfl
  change D (upper q) = _
  rcases lt_trichotomy q 1 with hq | rfl | hq
  · rw [upper_off_cut (z := (q : ℂ)) (by intro _; simp; exact_mod_cast hq)]
  · simp [upper, piC]
  have hx : 1 < (q : ℝ) := by exact_mod_cast hq
  have he := jump_on_cut hx
  rw [Complex.ofReal_log (zero_le_one.trans hx.le), Complex.ofReal_ratCast] at he
  rw [sub_eq_iff_eq_add.mp he, map_add]
  have h1 : D (2 * piC * Complex.I * Complex.log (q : ℂ)) = 0 :=
    D.constField.mul_mem
      (D.constField.mul_mem (D.constField.mul_mem (deriv_two D) h.pi) (deriv_I D)) (h.log q)
  rw [h1, zero_add]

theorem Fixes.reduce (h : Fixes D) {L : SymbolSpace →ₗ[ℚ] ℂ}
    (e : ∀ s ∈ Ioo (0 : ℚ) 1, D (li2 (s : ℂ)) = L (liSymbol s)) (b : Bool) (q : ℚ) :
    D (ratValue b q) = L (liSymbol q) := by
  rw [h.branch]
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · have hn : q - 1 < 0 := by linarith
    have hy : q / (q-1) ∈ Ioo (0 : ℚ) 1 :=
      ⟨div_pos_of_neg_of_neg hq hn, (div_lt_iff_of_neg hn).mpr (by linarith)⟩
    rw [h.landen hq, e _ hy, liSymbol_landen, map_neg, neg_neg]
  · simp
  rcases lt_trichotomy q 1 with ht | rfl | ht
  · exact e q ⟨hq,ht⟩
  · simpa using h.sixth
  · have hy : q⁻¹ ∈ Ioo (0 : ℚ) 1 := ⟨inv_pos.mpr hq, inv_lt_one_of_one_lt₀ ht⟩
    rw [h.inversion ht, e _ hy, liSymbol_inv, map_neg, neg_neg]

end Li2Project.Rank
