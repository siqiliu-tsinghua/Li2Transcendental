module

public import Li2Project.Analysis.Derivative
public import Li2Project.Analysis.Nonzero
public import Li2Project.Orbit.Comparison
public import Li2Project.Rank.Fixes

/-! The real traverse between two ordinary points in (0,1).
Its first two coefficients at 0 and its mixed coefficient at 01
are computed using regularization at 0 and the shuffle law. -/

@[expose] public noncomputable section

namespace Li2Project.Rank
open OAI.NumberTheory.Transcendence Curves Curves.Series Curves.Tangent MixedTate
open Set Period
open scoped ComplexConjugate

abbrev poles := liPole (1 : ℂˣ)
abbrev endpoint (s : ℚ) : Endpoint ℂ := (s,1)

theorem clear : Clear poles := by
  intro x hx
  rw [mem_poleDomain]
  intro b
  cases b
  · rw [liPole_false]
    exact_mod_cast hx.1.ne'
  · simp [poles, hx.2.ne]

theorem real_mem {s : ℚ} (hs : s ∈ Ioo (0 : ℚ) 1) : (s : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩

theorem inside {s : ℚ} (hs : s ∈ Ioo (0 : ℚ) 1) : (s : ℂ) ∈ poleDomain poles := by
  simpa using clear _ (real_mem hs)

theorem lp_real {s : ℚ} (hs : 0 < s) : conj (lp s) = lp s := by
  have h : 0 ≤ (s : ℝ) := by exact_mod_cast hs.le
  simpa [Complex.ofReal_log h] using Complex.conj_ofReal (Real.log (s : ℝ))

theorem li_real {s : ℚ} (hs : s < 1) : conj (li2 (s : ℂ)) = li2 (s : ℂ) := by
  have h : OffCut (s : ℂ) := fun _ => by simp only [Complex.ratCast_re]; exact_mod_cast hs
  simpa using (li2_conj_off_cut h).symm

private def F (x : ℝ) := forward poles x [false,true] + li2 (x : ℂ)

private theorem deriv_F (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt F 0 x := by
  have h : OffCut (x : ℂ) := fun _ => hx.2
  have a := forward_deriv_cons clear hx false [true]
  have b := (li2_deriv h (by exact_mod_cast hx.1.ne')).comp_ofReal
  rw [liPole_false, sub_zero, forward_true clear hx, Units.val_one, mul_one] at a
  exact (a.add b).congr_deriv (by ring)

def left (s : ℚ) := forward poles (s : ℝ)
def right (s : ℚ) := backward poles (s : ℝ)
def along (s t : ℚ) := left t * antipode (left s)

variable {s t : ℚ} (hs : s ∈ Ioo (0 : ℚ) 1) (ht : t ∈ Ioo (0 : ℚ) 1)

include hs in
theorem left_mem : IsTraverse poles origin (endpoint s) (left s) := by
  simpa only [left, Complex.ofReal_ratCast] using traverse_forward clear (real_mem hs)

include hs in
theorem right_mem : IsTraverse poles finish (endpoint s) (right s) := by
  simpa only [right, Complex.ofReal_ratCast] using traverse_backward clear (real_mem hs)

include hs in
theorem left_zero : left s [false] = lp s := by
  rw [left, forward_letter clear (real_mem hs) _ (liPole_false _),
    Complex.ofReal_log (real_mem hs).1.le, Complex.ofReal_ratCast]

include hs in
theorem right_zero : right s [false] = lp s := by
  rw [right, backward, frame_letter _ _ (clear.slit_one (real_mem hs))]
  simp [poles, lp]

include hs in
theorem left_one : left s [true] = lp (1-s) := by
  rw [left, forward_true clear (real_mem hs)]
  simp [lp]

include hs ht

theorem along_mem : IsTraverse poles (endpoint s) (endpoint t) (along s t) :=
  (left_mem ht).mul (left_mem hs).antipode

theorem along_letter (i : Bool) : along s t [i] = left t [i] - left s [i] := by
  simp [along, Series.mul_singleton, (left_mem ht).aug, (left_mem hs).aug, sub_eq_add_neg, add_comm]

theorem along_zero : along s t [false] = lp t - lp s := by
  rw [along_letter hs ht, left_zero ht, left_zero hs]

theorem along_one : along s t [true] = lp (1-t) - lp (1-s) := by
  rw [along_letter hs ht, left_one ht, left_one hs]

theorem along_aa : along s t [false,false] = (lp t - lp s)^2 / 2 := by
  have h := (along_mem hs ht).shuffle.shuffle [false] [false]
  simp [shuffleSum_cons_cons, along_zero hs ht] at h
  linear_combination h / 2

theorem along_ab : along s t [false,true] =
    li2 (s : ℂ) - li2 (t : ℂ) - (lp t - lp s) * lp (1-s) := by
  have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (deriv_F x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (deriv_F x hx).deriv) (real_mem hs) (real_mem ht)
  simp only [F, Complex.ofReal_ratCast] at h
  have e : along s t * left s = left t := by
    rw [along, mul_assoc, ← (left_mem hs).shuffle.inverse_eq_antipode,
      Ring.inverse_mul_cancel _ (left_mem hs).unit, mul_one]
  have a := congrArg (fun u : Words ℂ Bool => u [false,true]) e
  rw [two_letters, (along_mem hs ht).aug, (left_mem hs).aug, left_one hs,
    along_zero hs ht] at a
  unfold left at a
  linear_combination a - h

end Li2Project.Rank
