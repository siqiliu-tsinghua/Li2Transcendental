module

public import Li2Project.Analysis.Series
public import Li2Project.Statements

/-!
The symmetric path proof uses only the real series, with convergence obtained
from the Basel series. There is no Dirichlet L-value input in this computation.
-/

public noncomputable section

namespace Li2Project
open Complex
open scoped ComplexConjugate

theorem catalan_summable :
    Summable (fun j : ℕ => (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded (hasSum_zeta_two.summable.comp_injective
    (i := fun n : ℕ => 2 * n + 1) (by intro n m h; dsimp at h; omega)) ?_
  intro j
  simp [norm_div]

theorem li2_I_sub_negI : li2 I - li2 (-I) = 2 * I * (catalan : ℂ) := by
  apply ((li2_hasSum_zeroBased (z := I) (by simp)).sub
    (li2_hasSum_zeroBased (z := -I) (by simp))).unique
  rw [← zero_add (2 * I * (catalan : ℂ))]
  apply HasSum.even_add_odd
  · convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0) using 1
    funext n
    simp only [pow_mul, neg_sq, sub_self]
  · convert (Complex.hasSum_ofReal.mpr catalan_summable.hasSum).mul_left (2 * I) using 1
    funext n
    simp only [pow_succ' _ (2 * n), pow_mul, neg_sq, I_sq]
    push_cast
    ring
    rfl

theorem li2_I_im : (li2 I).im = catalan := by
  have hc : li2 (-I) = conj (li2 I) := by
    simpa using li2_conj_off_cut (z := I) (by simp [OffCut])
  have h := congrArg Complex.im li2_I_sub_negI
  rw [hc] at h
  simp at h
  linarith

theorem catalan_pos : 0 < catalan := by
  have hz : OffCut I := by simp [OffCut]
  rw [← li2_I_im, li2_eq_core hz]
  apply integral_functional_pos imCLM (continuousOn_inner hz)
  intro s hs
  apply integral_functional_pos imCLM (continuousOn_kernel hz hs)
  intro t ht
  change 0 < (kernel I s t).im
  rw [kernel_im, I_im]
  exact div_pos one_pos (normSq_pos.mpr (denom_ne_zero hz hs ht))

theorem catalan_ne_zero : catalan ≠ 0 := catalan_pos.ne'

theorem li2_I : li2 I = -(piC ^ 2 / 48) + I * catalan := by
  have h := li2_double (z := I) (by simp)
  rw [I_sq, li2_neg_one] at h
  linear_combination h / 2 + li2_I_sub_negI / 2

theorem li2_negI : li2 (-I) = -(piC ^ 2 / 48) - I * catalan := by
  linear_combination li2_I - li2_I_sub_negI

end Li2Project
