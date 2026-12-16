module

public import Li2Project.Algebra.LogList
public import Li2Project.Conditional.LogProjection

/-! A multiplicatively independent family allows an independent
choice of logarithm, lower dilogarithm, or upper dilogarithm at
each index, while retaining π and G. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence IntermediateField Complex

def logOrDilog (kind : Option Bool) (z : ℂ) : ℂ :=
  kind.elim (log z) (fun b => branchValue b z)

private def factorAt (kind : Option Bool) (z : ℂ) : ℂ :=
  kind.elim 1 (fun b => branchSlope b z)

private theorem factorAt_ne (kind : Option Bool) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    factorAt kind z ≠ 0 := by
  cases kind with
  | none => exact one_ne_zero
  | some b => exact branchSlope_ne b h0 h1

private theorem velocity_at {E : CDer} (he : LogVelocity E) (kind : Option Bool)
    {z : ℂ} (hz : z ∈ qbar) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    E (logOrDilog kind z) = E (log z) * factorAt kind z := by
  cases kind with
  | none => exact (mul_one _).symm
  | some b => exact he.branch b hz h0 h1

variable {ι : Type*} {z : ι → ℂ}

theorem logList_regular (hl : LinearIndependent ℚ (logList z)) (i : ι) :
    z i ≠ 0 ∧ z i ≠ 1 := by
  have hn : log (z i) ≠ 0 := hl.ne_zero (some i)
  constructor <;> intro h <;> simp [h] at hn

theorem logList_algebraic_exp (hz : ∀ i, z i ∈ qbar) (hl : LinearIndependent ℚ (logList z))
    (i : Option ι) : exp (logList z i) ∈ qbar := by
  cases i with
  | none => exact two_pi_I_mem_logSpace
  | some i =>
    change exp (log (z i)) ∈ qbar
    rw [exp_log (logList_regular hl i).1]
    exact hz i

theorem prescribe_of_log_projection (proj : LogProjection) (hz : ∀ i, z i ∈ qbar)
    (ha : AlgebraicIndependent qbar (logList z)) (kind : ι → Option Bool) (y : ι → ℂ) :
    ∃ E : CDer, LogVelocity E ∧ ∀ i, E (logOrDilog (kind i) (z i)) = y i := by
  let v (j : Option ι) : ℂ := j.elim 0 (fun i => y i / factorAt (kind i) (z i))
  obtain ⟨D,hD⟩ := FieldDerivation.derivation_of_independent
    (ha.restrictScalars (algebraMap ℚ qbar).injective) v
  have hπ : D piC = 0 := Period.deriv_pi_of_tate (hD none)
  obtain ⟨E,hE,e⟩ := proj D hπ
  refine ⟨E,hE,fun i => ?_⟩
  obtain ⟨h0,h1⟩ := logList_regular
    (ha.restrictScalars (algebraMap ℚ qbar).injective).linearIndependent i
  have hd : D (log (z i)) = y i / factorAt (kind i) (z i) := hD (some i)
  rw [velocity_at hE _ (hz i) h0 h1, e _ (by rw [exp_log h0]; exact hz i), hd,
    div_mul_cancel₀ _ (factorAt_ne _ h0 h1)]

theorem independent_of_log_projection (h4 : T4) (proj : LogProjection) (hz : ∀ i, z i ∈ qbar)
    (ha : AlgebraicIndependent qbar (logList z)) (kind : ι → Option Bool) :
    AlgebraicIndependent qbar
      (Sum.elim (piPair catalan) (fun i => logOrDilog (kind i) (z i))) := by
  refine ai_sum_iff.mpr ⟨h4,CDer.algebraicIndependent fun y => ?_⟩
  obtain ⟨E,hE,e⟩ := prescribe_of_log_projection proj hz ha kind y
  refine ⟨E,adjoin_le_iff.mpr ?_,e⟩
  rintro _ ⟨i,rfl⟩
  exact hE.fixes_pair i

end Li2Project
