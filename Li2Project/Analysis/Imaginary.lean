module

public import Li2Project.Analysis.Nonzero

/-! The principal dilogarithm preserves the sign of the imaginary
part off the real line. In particular it is nonreal at every root
of unity other than ±1. -/

public noncomputable section

namespace Li2Project
open Set
open scoped ComplexConjugate

variable {z : ℂ}

theorem li2_im_mul_pos (hz : z.im ≠ 0) : 0 < z.im * (li2 z).im := by
  have ho : OffCut z := fun e => False.elim (hz e)
  rw [li2_eq_core ho]
  let f := z.im • Complex.imCLM
  change 0 < f (core z)
  apply integral_functional_pos f (continuousOn_inner ho)
  intro s hs
  apply integral_functional_pos f (continuousOn_kernel ho hs)
  intro t ht
  change 0 < z.im * (kernel z s t).im
  rw [kernel_im, ← mul_div_assoc]
  exact div_pos (mul_self_pos.mpr hz) (Complex.normSq_pos.mpr (denom_ne_zero ho hs ht))

theorem li2_im_ne_zero (hz : z.im ≠ 0) : (li2 z).im ≠ 0 :=
  right_ne_zero_of_mul (li2_im_mul_pos hz).ne'

theorem root_im_ne_zero (hf : IsOfFinOrder z) (h1 : z ≠ 1) (hm : z ≠ -1) : z.im ≠ 0 := by
  intro h
  have he : (z.re : ℂ) = z := Complex.ext rfl h.symm
  have hn : |z.re| = 1 := by rw [← Real.norm_eq_abs, ← Complex.norm_real, he, hf.norm_eq_one]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hn with hh | hh
  · exact h1 (Complex.ext hh h)
  · exact hm (Complex.ext (by simpa using hh) (by simpa using h))

theorem root_difference_ne_zero (hf : IsOfFinOrder z) (h1 : z ≠ 1) (hm : z ≠ -1) :
    li2 z - conj (li2 z) ≠ 0 :=
  sub_ne_zero.mpr fun e => li2_im_ne_zero (root_im_ne_zero hf h1 hm)
    (Complex.conj_eq_iff_im.mp e.symm)

end Li2Project
