module

public import Li2Project.Rank.Bilinear
public import Li2Project.Analysis.Reflection

/-! On the unit interval the square path removes the diagonal, and
Euler reflection isolates the alternating part of the bilinear form. -/

public noncomputable section

namespace Li2Project.Rank
open OAI.NumberTheory.Transcendence
open Set

variable {D : CDer} {B : Bilinear} {s : ℚ}

theorem complement (hs : s ∈ Ioo (0 : ℚ) 1) : 1-s ∈ Ioo (0 : ℚ) 1 :=
  ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩

theorem Fixes.sixth (h : Fixes D) : D (piC ^ 2 / 6) = 0 :=
  D.constField.div_mem (D.constField.pow_mem h.pi 2)
    (show D 6 = 0 by simpa using D.map_natCast 6)

theorem Fixes.reflection (h : Fixes D) (hs : s ∈ Ioo (0 : ℚ) 1) :
    D (li2 (s : ℂ)) + D (li2 ((1-s : ℚ) : ℂ)) = 0 := by
  have hz : (s : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inl (by simp; exact_mod_cast hs.1))
  have hw : 1 - (s : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inl (by simp; exact_mod_cast hs.2))
  have e := li2_reflection hz hw
  rw [← Rat.cast_one (α := ℂ), ← Rat.cast_sub] at e
  have he := congrArg D e
  rw [map_add, map_add, h.sixth, D.leibniz, h.log (1-s), h.log s, smul_zero,
    smul_zero, add_zero, add_zero] at he
  exact he

private theorem lp_square (hs : 0 < s) : lp (s*s) - lp s = lp s := by
  have h : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [lp, lp, log_rat_branch, log_rat_branch, ite_eq_right (not_lt.mpr hs.le),
    ite_eq_right (not_lt.mpr (mul_pos hs hs).le), Rat.cast_mul, Real.log_mul h h,
    Complex.ofReal_add]
  ring

theorem Equations.diag (a : Equations B D) (hs : s ∈ Ioo (0 : ℚ) 1) :
    B (lp s) (lp s) = 0 := by
  have w : s*s < s := mul_lt_of_lt_one_right hs.1 hs.2
  have g := (a s (s*s) hs ⟨mul_pos hs.1 hs.1, w.trans hs.2⟩ w.ne').1
  rwa [lp_square hs.1] at g

theorem Equations.evaluate (a : Equations B D) (h : Fixes D)
    (hs : s ∈ Ioo (0 : ℚ) 1) :
    D (li2 (s : ℂ)) = B (lp (1-s)) (lp s) := by
  have r := h.reflection hs
  by_cases e : s = 1-s
  · rw [← e] at r ⊢
    rw [a.diag hs]
    linear_combination r / 2
  have g := (a s (1-s) hs (complement hs) e).2
  rw [sub_sub_cancel, map_neg, LinearMap.neg_apply, map_sub, map_sub, a.diag (complement hs)] at g
  linear_combination (r - g) / 2

theorem Equations.alternating (a : Equations B D) (h : Fixes D)
    (hs : s ∈ Ioo (0 : ℚ) 1) :
    2 * D (li2 (s : ℂ)) = B (lp (1-s)) (lp s) - B (lp s) (lp (1-s)) := by
  have e := a.evaluate h (complement hs)
  rw [sub_sub_cancel] at e
  rw [← e, ← a.evaluate h hs]
  linear_combination h.reflection hs

end Li2Project.Rank
