module

public import Li2Project.Conditional.DegreeTwo
public import Li2Project.Algebra.LogList
public import OAI.NumberTheory.Transcendence.Shared.TatePi

/-! The jump contributes a logarithm at each index. Prescribing the same
velocity on the two sides kills this logarithm and allows projection
to a derivation over the entire one-motive field. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence MixedTate IntermediateField Complex

variable {ι : Type*} {F K : IntermediateField qbar ℂ} {x : ι → ℝ}

def lips (x : ι → ℝ) (i : ι × Bool) := branchValue i.2 (x i.1)

theorem prescribe_over {ι : Type*} {x : ι → ℂ} (h : AlgebraicIndependent F x) (y : ι → ℂ) :
    ∃ D : CDer, F ≤ D.constField ∧ ∀ i, D (x i) = y i := by
  obtain ⟨D,e⟩ := FieldDerivation.derivation_of_independent h y
  exact ⟨D.restrictScalars ℚ,fun z hz => D.map_algebraMap ⟨z,hz⟩,e⟩

theorem deriv_jump {D : CDer} (hπ : D piC = 0) {t : ℝ} (ht : 1 < t) :
    D (upper t) - D (li2 t) = tatePeriod * D (log t) := by
  rw [← map_sub, jump_on_cut ht, ofReal_log (zero_le_one.trans ht.le)]
  change D (tatePeriod * log t) = _
  rw [D.leibniz, Period.deriv_tate hπ, smul_zero, add_zero, smul_eq_mul]

variable (hx : ∀ i, 1 < x i) (hπ : piC ∈ F)

include hx hπ

theorem logs_of_lips (hi : AlgebraicIndependent F (lips x)) :
    AlgebraicIndependent F (fun i => log (x i)) := by
  refine CDer.algebraicIndependent fun y => ?_
  obtain ⟨D,hD,e⟩ := prescribe_over hi (fun i => if i.2 then tatePeriod * y i.1 else 0)
  refine ⟨D,hD,fun i => ?_⟩
  have hu : D (upper (x i)) = tatePeriod * y i := e (i,true)
  have hl : D (li2 (x i)) = 0 := e (i,false)
  apply mul_left_cancel₀ tatePeriod_ne_zero
  rw [← deriv_jump (D := D) (hD hπ) (hx i),hu,hl,sub_zero]

theorem lower_of_lips (proj : DegreeTwoProjection) (ha : ∀ i, (x i : ℂ) ∈ qbar)
    (hi : AlgebraicIndependent F (lips x)) :
    AlgebraicIndependent F1 (fun i => li2 (x i)) := by
  refine CDer.algebraicIndependent fun y => ?_
  obtain ⟨D,hD,e⟩ := prescribe_over hi (fun i => y i.1)
  have hd : D piC = 0 := hD hπ
  obtain ⟨E,hE,_,he⟩ := proj D hd
  refine ⟨E,hE,fun i => ?_⟩
  have hu : D (upper (x i)) = y i := e (i,true)
  have hl : D (li2 (x i)) = y i := e (i,false)
  have h0 := deriv_jump hd (hx i)
  rw [hu,hl,sub_self] at h0
  have hg := (mul_eq_zero.mp h0.symm).resolve_left tatePeriod_ne_zero
  exact (he _ (ha i) hg false).trans hl

theorem lips_of_lower (hfk : F ≤ K) (hs : ∀ i, log (x i) ∈ K)
    (hg : AlgebraicIndependent F (fun i => log (x i)))
    (hl : AlgebraicIndependent K (fun i => li2 (x i))) :
    AlgebraicIndependent F (lips x) := by
  refine CDer.algebraicIndependent fun y => ?_
  obtain ⟨D,hD,d⟩ := prescribe_over hg (fun i => (y (i,true) - y (i,false)) / tatePeriod)
  obtain ⟨E,hE,e⟩ := prescribe_over hl (fun i => y (i,false) - D (li2 (x i)))
  have hf : F ≤ (D+E).constField := by
    intro z hz
    change D z + E z = 0
    rw [show D z = 0 from hD hz,show E z = 0 from hE (hfk hz),add_zero]
  have h (i : ι) : (D+E) (li2 (x i)) = y (i,false) := by
    rw [Derivation.add_apply,e,add_sub_cancel]
  refine ⟨D+E,hf,?_⟩
  rintro ⟨i,_ | _⟩
  · exact h i
  · have u := deriv_jump (D := D+E) (hf hπ) (hx i)
    rw [h,Derivation.add_apply (log (x i)),d,show E (log (x i)) = 0 from hE (hs i),
      add_zero,div_eq_inv_mul,mul_inv_cancel_left₀ tatePeriod_ne_zero] at u
    exact sub_left_inj.mp u

end Li2Project
