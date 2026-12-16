module

public import Li2Project.Analysis.Nonzero
public import Li2Project.Orbit.Kummer

/-! Extend the infinitesimal formulas to the point 1 and to the lower lip of the cut. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence

theorem logB_on_cut {x : ℝ} (hx : 1 < x) :
    logB x = logB (x : ℂ)⁻¹ - Real.log x - piC * Complex.I := by
  have hx0 := zero_lt_one.trans hx
  have hi : 0 < 1 - x⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)
  have he : (1 : ℂ) - x = x * (((1 - x⁻¹ : ℝ) : ℂ) * -1) := by
    have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    push_cast
    field_simp
    ring
  rw [logB, logB, he, Complex.log_ofReal_mul hx0 (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr hi.ne') (by norm_num)),
    Complex.log_ofReal_mul hi (by norm_num), Complex.log_neg_one, piC,
    Complex.ofReal_log hi.le]
  push_cast
  ring

private theorem d3 (D : CDer) : D 3 = 0 := by simpa using D.map_natCast 3
private theorem d6 (D : CDer) : D 6 = 0 := by simpa using D.map_natCast 6

theorem weight_at_one {D : CDer} (hπ : D piC = -2 * piC) :
    D (li2 1) = -4 * li2 1 := by
  rw [li2_one]
  simp only [pow_two, D.leibniz_div, D.leibniz, smul_eq_mul, d6, hπ]
  ring

theorem weight_on_cut {D : CDer} {x : ℝ} (hx : 1 < x)
    (hπ : D piC = -2 * piC) (hl : D (Real.log x) = -2 * (Real.log x : ℂ))
    (hi : D (li2 (x : ℂ)⁻¹) = -4 * li2 (x : ℂ)⁻¹) :
    D (li2 x) = -4 * li2 x := by
  rw [li2_on_cut hx, ← li2_eq_core (inv_offCut hx)]
  simp only [pow_two, map_sub, D.leibniz_div, D.leibniz, smul_eq_mul, deriv_I,
    d3, deriv_two, hπ, hl, hi]
  ring

theorem primeAction_of_offCut {p : Nat.Primes} {D : CDer}
    (hd : PrimeDirection p D)
    (hoff : ∀ q : ℚ, q ≠ 0 → OffCut q → D (li2 q) = vp p q * logB q) :
    PrimeAction p D := by
  refine ⟨hd, ?_⟩
  intro q h0 h1
  rcases lt_or_gt_of_ne h1 with h | h
  · exact hoff q h0 (by intro _; simp; exact_mod_cast h)
  have hx : 1 < (q : ℝ) := by exact_mod_cast h
  have hq : (q : ℂ) = ((q : ℝ) : ℂ) := by simp
  have hqi : ((q⁻¹ : ℚ) : ℂ) = ((q : ℝ) : ℂ)⁻¹ := by simp
  have hi := hoff q⁻¹ (inv_ne_zero h0) (hqi.symm ▸ inv_offCut hx)
  rw [hqi, vp_inv, Int.cast_neg] at hi
  have hl : D (Real.log (q : ℝ)) = vp p q := by
    rw [Complex.ofReal_log (zero_le_one.trans hx.le), ← hq, hd.log_rat h0]
  rw [hq, logB_on_cut hx, li2_on_cut hx, ← li2_eq_core (inv_offCut hx)]
  simp only [pow_two, map_sub, D.leibniz_div, D.leibniz, smul_eq_mul, deriv_I,
    d3, deriv_two, hd.1, hl, hi]
  ring

def WeightAction (D : CDer) : Prop :=
  D piC = -2 * piC ∧ (∀ z : ℂ, Complex.exp z ∈ qbar → D z = -2 * z) ∧
    ∀ z : ℂ, z ∈ qbar → D (li2 z) = -4 * li2 z ∧ D (upper z) = -4 * upper z

theorem weightAction_of_offCut (D : CDer) (hπ : D piC = -2 * piC)
    (hlog : ∀ z : ℂ, Complex.exp z ∈ qbar → D z = -2 * z)
    (hoff : ∀ z : ℂ, z ∈ qbar → z ≠ 0 → OffCut z → D (li2 z) = -4 * li2 z) :
    WeightAction D := by
  refine ⟨hπ,hlog,?_⟩
  intro z hz
  have hreal {x : ℝ} (hx : 1 < x) (ha : (x : ℂ) ∈ qbar) :
      D (Real.log x) = -2 * (Real.log x : ℂ) := by
    apply hlog
    rwa [← Complex.ofReal_exp, Real.exp_log (zero_lt_one.trans hx)]
  have hlo : D (li2 z) = -4 * li2 z := by
    by_cases hne : z = 0
    · simp [hne]
    rcases cases_cut z with h | rfl | ⟨x, hx, rfl⟩
    · exact hoff z hz hne h
    · exact weight_at_one hπ
    · exact weight_on_cut hx hπ (hreal hx hz)
        (hoff _ (qbar.inv_mem hz) (inv_ne_zero hne) (inv_offCut hx))
  refine ⟨hlo,?_⟩
  rcases cases_cut z with h | rfl | ⟨x,hx,rfl⟩
  · rwa [upper_off_cut h]
  · rw [show upper 1 = li2 1 by simp [upper,piC]]
    exact hlo
  · rw [sub_eq_iff_eq_add.mp (jump_on_cut hx)]
    simp only [map_add,hlo,D.leibniz,smul_eq_mul,deriv_I,deriv_two,hπ,hreal hx hz]
    ring

theorem t1_of_weightAction {D : CDer} (h : WeightAction D) : T1 := by
  intro z ha hz
  obtain ⟨hl,hu⟩ := h.2.2 z (mem_algebraicClosure_iff.mpr ha)
  have upper_ne : upper z ≠ 0 :=
    star_ne_zero.mpr (li2_ne_zero (star_ne_zero.mpr hz))
  constructor
  · exact transcendental_of_moved D (hl.symm ▸ mul_ne_zero (by norm_num) (li2_ne_zero hz))
  · exact transcendental_of_moved D (hu.symm ▸ mul_ne_zero (by norm_num) upper_ne)

theorem t1_of_weight (D : CDer) (hπ : D piC = -2 * piC)
    (hlog : ∀ z : ℂ, Complex.exp z ∈ qbar → D z = -2 * z)
    (hoff : ∀ z : ℂ, z ∈ qbar → z ≠ 0 → OffCut z → D (li2 z) = -4 * li2 z) :
    T1 :=
  t1_of_weightAction (weightAction_of_offCut D hπ hlog hoff)

end Li2Project
