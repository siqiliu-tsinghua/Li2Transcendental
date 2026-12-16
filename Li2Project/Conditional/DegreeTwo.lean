module

public import Li2Project.Orbit.DegreeTwo
public import Li2Project.Conditional.LogProjection

/-! Project a derivation to weight −4. It now fixes F₁ and keeps its
original values on all dilogarithms whose argument logs it killed. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence Curves MixedTate MumfordTate Groups Period
open Complex

def DegreeTwoProjection : Prop := ∀ D : CDer, D piC = 0 →
  ∃ E : CDer, F1 ≤ E.constField ∧ WeightVelocity HGeometric (-4) D E ∧
    ∀ z : ℂ, z ∈ qbar → D (log z) = 0 →
    ∀ b : Bool, E (branchValue b z) = D (branchValue b z)

private theorem branch_fixed_of_off {E : CDer} (hπ : E piC = 0)
    (h : ∀ z : ℂ, z ∈ qbar → z ≠ 0 → OffCut z → E (log z) = 0 → E (li2 z) = 0)
    {z : ℂ} (ha : z ∈ qbar) (hl : E (log z) = 0) (b : Bool) :
    E (branchValue b z) = 0 := by
  have h6 : E 6 = 0 := by simpa using E.map_natCast 6
  by_cases h0 : z = 0
  · simp [h0,branchValue]
  rcases cases_cut z with ho | rfl | ⟨x,hx,rfl⟩
  · simpa only [branchValue, upper_off_cut ho, ite_self] using h z ha h0 ho hl
  · have e : upper 1 = li2 1 := by simp [upper,piC]
    simp only [branchValue,e,ite_self,li2_one]
    exact E.constField.div_mem (E.constField.pow_mem hπ 2) h6
  have hp := zero_lt_one.trans hx
  have hi : E (li2 (x : ℂ)⁻¹) = 0 := by
    apply h _ (qbar.inv_mem ha) (inv_ne_zero h0) (inv_offCut hx)
    rw [log_inv _ (slitPlane_arg_ne_pi (mem_slitPlane_iff.mpr (.inl hp))),map_neg,hl,neg_zero]
  have hw : E (li2 x) = 0 := by
    rw [li2_cut_inversion hx]
    simp [pow_two,E.leibniz,E.leibniz_div,hπ,deriv_two,deriv_I,h6,hl,hi]
  cases b
  · exact hw
  change E (upper x) = 0
  rw [sub_eq_iff_eq_add.mp (jump_on_cut hx),ofReal_log hp.le]
  simp [E.leibniz,hπ,deriv_two,deriv_I,hl,hw]

theorem degree_two_of_geometric [FreeLine] [OneKummerTheory] [GeometricGeneric]
    (hp : MTPaths) (hg : MTGeo) (ho : OneGeometric) (hs : ShortF1) (hπ : piC ∈ F1) :
    DegreeTwoProjection := by
  intro D hD
  obtain ⟨E,hE⟩ := WeightVelocity.exists_of_generic geometric_generic.toIsGeneric (-2) D
  obtain ⟨F,hF⟩ := WeightVelocity.exists_of_generic geometric_generic.toIsGeneric (-4) D
  have hf : F1 ≤ F.constField := le_trans hs (hF.short_le (by decide))
  have hk (x : ℂ) (hx : exp x ∈ qbar) :=
    project_kummer (hE (ho _ _ _ _ (isOneMotivic_kummer hx))) hD
  have he := deriv_pi_of_tate (hk 0 (by simp)).1
  have hfπ : F piC = 0 := hf hπ
  have hfLog (z : ℂ) (ha : z ∈ qbar) : F (log z) = 0 := by
    by_cases h0 : z = 0
    · simp [h0]
    exact hf (logField_le_F1 (mem_logField (by rw [exp_log h0]; exact ha)))
  have h : ∀ z : ℂ, z ∈ qbar → z ≠ 0 → OffCut z → (F-D) (log z) = 0 → (F-D) (li2 z) = 0 := by
    intro z ha hn hz hl
    have h1 : E (log z) = 0 := by
      rw [(hk _ (by rw [exp_log hn]; exact ha)).2]
      simpa [hfLog z ha] using hl
    have hw := block_geometric_of_mt hp hg (ξ := Units.mk0 z hn) ha
    exact sub_eq_zero.mpr (derivative_degree_two (ξ := Units.mk0 z hn) hz hD
      (hE hw) (hF hw) he h1)
  refine ⟨F,hf,hF,fun z ha hl b => sub_eq_zero.mp ?_⟩
  have e : (F-D) piC = 0 := by simp [hfπ,hD]
  exact branch_fixed_of_off e h ha (by simp [hfLog z ha,hl]) b

end Li2Project
