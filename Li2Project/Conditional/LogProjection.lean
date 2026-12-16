module

public import Li2Project.Conditional.Geometric
public import Li2Project.Catalan.Series
public import Li2Project.Analysis.Branch

/-! A weight-minus-two projection retains an arbitrary derivation
on the logarithms of algebraic numbers, provided it fixes π. The
projected derivation also kills Catalan's constant. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence Curves MixedTate MumfordTate Groups Period
open Complex

structure LogVelocity (E : CDer) : Prop where
  pi : E piC = 0
  off : ∀ z : ℂ, z ∈ qbar → z ≠ 0 → OffCut z → E (li2 z) = E (log z) * logB z

def LogProjection : Prop := ∀ D : CDer, D piC = 0 →
  ∃ E : CDer, LogVelocity E ∧ ∀ x : ℂ, exp x ∈ qbar → E x = D x

theorem weighted_log_projection_of_geometric [FreeLine] [OneKummerTheory] [GeometricGeneric]
    (hp : MTPaths) (hg : MTGeo) (ho : OneGeometric) (D : CDer) (hD : D piC = 0) :
    ∃ E : CDer, LogVelocity E ∧ WeightVelocity HGeometric (-2) D E ∧
      ∀ x : ℂ, exp x ∈ qbar → E x = D x := by
  obtain ⟨E,hE⟩ := WeightVelocity.exists_of_generic geometric_generic.toIsGeneric (-2) D
  have hk (x : ℂ) (hx : exp x ∈ qbar) :=
    project_kummer (hE (ho _ _ _ _ (isOneMotivic_kummer hx))) hD
  have hπ := deriv_pi_of_tate (hk 0 (by simp)).1
  refine ⟨E,⟨hπ,?_⟩,hE,fun x hx => (hk x hx).2⟩
  intro z hz hn hc
  exact derivative_li2 (ξ := Units.mk0 z hn) hc (hE (block_geometric_of_mt hp hg hz)) hπ

theorem log_projection_of_geometric [FreeLine] [OneKummerTheory] [GeometricGeneric]
    (hp : MTPaths) (hg : MTGeo) (ho : OneGeometric) : LogProjection := by
  intro D hD
  obtain ⟨E,hv,_,he⟩ := weighted_log_projection_of_geometric hp hg ho D hD
  exact ⟨E,hv,he⟩

/-- An independent choice of lip for each input, including complex inputs. -/
def branchValue (b : Bool) (z : ℂ) := if b then upper z else li2 z

def branchSlope (b : Bool) (z : ℂ) :=
  if b ∧ z.im = 0 ∧ 1 < z.re then star (logB z) else logB z

theorem branchSlope_ne {z : ℂ} (b : Bool) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    branchSlope b z ≠ 0 := by
  unfold branchSlope
  split
  · exact star_ne_zero.mpr (logB_ne_zero h0 h1)
  · exact logB_ne_zero h0 h1

private theorem star_logB_cut {x : ℝ} (hx : 1 < x) :
    star (logB x) = logB x + 2 * piC * I := by
  have h : 0 < x - 1 := sub_pos.mpr hx
  have e : (1 : ℂ) - x = ((x-1 : ℝ) : ℂ) * (-1) := by push_cast; ring
  rw [logB, e, log_ofReal_mul h (by norm_num), log_neg_one]
  simp [piC]
  ring

namespace LogVelocity

variable {E : CDer} (he : LogVelocity E)
include he

theorem catalan_fixed : E (catalan : ℂ) = 0 := by
  have hi := he.off I (isIntegral_I ℚ) I_ne_zero (by simp [OffCut])
  have hd : E (log I) = 0 := by
    rw [log_I]
    change E (piC / 2 * I) = 0
    simp [E.leibniz,E.leibniz_div,he.pi,deriv_two,deriv_I]
  have hc : E 48 = 0 := by simpa using E.map_natCast 48
  rw [li2_I,hd,zero_mul] at hi
  simpa [E.leibniz,E.leibniz_div,pow_two,he.pi,hc,deriv_I,I_ne_zero] using hi

theorem fixes_pair (i : Option Unit) : E (piPair catalan i) = 0 := by
  cases i
  · exact he.pi
  · exact he.catalan_fixed

private theorem on_cut {x : ℝ} (hx : 1 < x) (ha : (x : ℂ) ∈ qbar) :
    E (li2 x) = E (log x) * logB x := by
  have hp := zero_lt_one.trans hx
  have h0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have hi := he.off _ (qbar.inv_mem ha) (inv_ne_zero h0) (inv_offCut hx)
  rw [log_inv _ (slitPlane_arg_ne_pi (mem_slitPlane_iff.mpr (.inl hp))), map_neg] at hi
  rw [li2_cut_inversion hx, logB_on_cut hx, ofReal_log hp.le]
  have h6 : E 6 = 0 := by simpa using E.map_natCast 6
  simp only [map_sub, map_add, map_neg, pow_two, E.leibniz, E.leibniz_div, smul_eq_mul, hi,
    he.pi, deriv_two, deriv_I, h6]
  ring

theorem branch (b : Bool) {z : ℂ} (ha : z ∈ qbar) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    E (branchValue b z) = E (log z) * branchSlope b z := by
  rcases cases_cut z with h | h | ⟨x,hx,rfl⟩
  · have hn : ¬(b ∧ z.im = 0 ∧ 1 < z.re) := fun g => (h g.2.1).asymm g.2.2
    simp only [branchValue, upper_off_cut h, ite_self, branchSlope, ite_eq_right hn]
    exact he.off _ ha h0 h
  · contradiction
  cases b
  · simpa [branchValue,branchSlope] using he.on_cut hx ha
  · simp only [branchValue,branchSlope,ofReal_im,ofReal_re,hx,and_self,
      ↓reduceIte, star_logB_cut hx]
    rw [sub_eq_iff_eq_add.mp (jump_on_cut hx), ofReal_log (zero_le_one.trans hx.le),
      map_add, he.on_cut hx ha]
    simp only [E.leibniz,smul_eq_mul,deriv_two,he.pi,deriv_I]
    ring

end LogVelocity
end Li2Project
