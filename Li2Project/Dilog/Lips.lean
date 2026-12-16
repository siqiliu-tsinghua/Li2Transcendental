module

public import Li2Project.Algebra.TwoDirections
public import Li2Project.Dilog.Multiplicative
public import Li2Project.Analysis.Special
import Li2Project.Orbit.Derivations

/-! The two boundary values are independent of one another for every
real algebraic argument greater than 1, including 2. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence Complex IntermediateField

theorem log_unit_direction {z : ℂ} (ha : z ∈ qbar) (hn : z ≠ 0) (hf : ¬IsOfFinOrder z) :
    ∃ E : CDer, LogVelocity E ∧ E (log z) = 1 := by
  let f := fun _ : Unit => z
  have h : ∀ i, f i ∈ qbar := fun _ => ha
  have hl := (logList_independent_iff f).mpr (multiplicativelyIndependent_singleton hn hf)
  have hi := independent_logList h hl
  obtain ⟨E,hE,e⟩ := prescribe_of_log_projection log_projection h hi (fun _ => none) (fun _ => 1)
  exact ⟨E,hE,e ()⟩

variable {x : ℝ} (hx : 1 < x) (ha : (x : ℂ) ∈ qbar)
include hx ha

/-- Equality with the product of logarithms would force every logarithmic
direction to kill log(1−x). The residual case x = 2 is evaluated directly. -/
theorem cut_residual_ne : li2 x - log x * logB x ≠ 0 := by
  have hp := zero_lt_one.trans hx
  have h0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have h1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx.ne'
  by_cases h2 : x = 2
  · subst x
    have hl : log (2 : ℂ) = (Real.log 2 : ℂ) := by simp
    have e : li2 2 - log 2 * logB 2 = piC ^ 2 / 4 := by
      rw [li2_two,hl,logB,show (1 : ℂ) - 2 = -1 by norm_num,log_neg_one]
      unfold piC
      ring
    rw [ofReal_ofNat,e]
    exact div_ne_zero (pow_ne_zero _ piC_ne_zero) (by norm_num)
  have hf : ¬ IsOfFinOrder (1 - (x : ℂ)) := by
    intro h
    have hn := h.norm_eq_one
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hx)] at hn
    exact h2 (by linarith)
  obtain ⟨E,he,hv⟩ := log_unit_direction (qbar.sub_mem qbar.one_mem ha)
    (sub_ne_zero.mpr h1.symm) hf
  have hB : E (logB x) = -1 := by rw [logB, map_neg, hv]
  have hd : E (li2 x) = E (log x) * logB x := he.branch false ha h0 h1
  intro hz
  rw [sub_eq_zero.mp hz,E.leibniz,hB,smul_eq_mul,smul_eq_mul,mul_comm (logB x)] at hd
  have hl : log x = 0 := by linear_combination -hd
  exact h1 ((exp_log h0).symm.trans (by rw [hl,exp_zero]))

theorem independent_lips :
    AlgebraicIndependent qbar (fun b => branchValue b x) := by
  have hp := zero_lt_one.trans hx
  have h0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have h1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx.ne'
  have hf : ¬ IsOfFinOrder (x : ℂ) := by
    intro h
    exact hx.ne (by simpa [Real.norm_eq_abs,abs_of_pos hp] using h.norm_eq_one.symm)
  obtain ⟨D,hd,hv⟩ := log_unit_direction ha h0 hf
  obtain ⟨W,hw⟩ := weight_realization
  have hl : D (li2 x) = logB x := by
    have e : D (li2 x) = D (log x) * logB x := hd.branch false ha h0 h1
    rwa [hv,one_mul] at e
  have hu : D (upper x) = logB x + 2 * piC * I := by
    rw [sub_eq_iff_eq_add.mp (jump_on_cut hx),ofReal_log hp.le,map_add,hl]
    simp [D.leibniz,deriv_two,deriv_I,hd.pi,hv,add_comm]
  have hw' := hw.2.2 (x : ℂ) ha
  apply ai_bot.mp
  apply independent_bool_of_det (D := W) (E := D) bot_le bot_le
  change W (li2 x) * D (upper x) - W (upper x) * D (li2 x) ≠ 0
  rw [hw'.1,hw'.2,hl,hu,sub_eq_iff_eq_add.mp (jump_on_cut hx),ofReal_log hp.le]
  convert mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-8 : ℂ) ≠ 0) piC_ne_zero)
    I_ne_zero) (cut_residual_ne hx ha) using 1
  ring

omit hx ha in
theorem independent_lips_iff {z : ℂ} (hz : IsAlgebraic ℚ z) :
    AlgebraicIndependent qbar (fun b => branchValue b z) ↔ z.im = 0 ∧ 1 < z.re := by
  have a := mem_algebraicClosure_iff.mpr hz
  constructor
  · intro hi
    have hne : upper z ≠ li2 z := fun h =>
      (by decide : true ≠ false) (hi.injective (show branchValue true z = branchValue false z from h))
    rcases cases_cut z with h | rfl | ⟨r,hr,rfl⟩
    · exact (hne (upper_off_cut h)).elim
    · exact (hne (by simp [upper,piC])).elim
    · exact ⟨ofReal_im _,hr⟩
  · rintro ⟨him,hre⟩
    have e : (z.re : ℂ) = z := Complex.ext rfl him.symm
    simpa only [e] using independent_lips hre (e.symm ▸ a)

end Li2Project
