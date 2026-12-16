module

public import Li2Project.Conditional.LipFamily
public import Li2Project.Dilog.ZetaLog
public import Li2Project.Dilog.Gradient
import OAI.NumberTheory.Transcendence.Shared.TatePi
import Li2Project.Algebra.Base

/-! Simultaneously adjoining both boundary values. The jump detects
multiplicative independence. Equal derivatives on each pair detect
independence over the one-motive field. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence MixedTate IntermediateField Complex Set

variable {ι : Type*} {F : IntermediateField qbar ℂ}

theorem multiplicative_of_logs {z : ι → ℂ} (hπ : piC ∈ F)
    (h : AlgebraicIndependent F (fun i => log (z i))) :
    MultiplicativelyIndependent z := by
  have ht : AlgebraicIndependent qbar (fun _ : Unit => tatePeriod) :=
    independent_tate
  have hl := ai_sum_iff.mpr ⟨ht, h.mono_base (adjoin_le_iff.mpr
    (range_subset_iff.mpr fun _ => (tatePeriod_mem_iff_pi _).mpr hπ))⟩
  let f : Option ι → Unit ⊕ ι := fun i => i.elim (.inl ()) Sum.inr
  have hi : Function.Injective f := by
    rintro (_ | i) (_ | j) e <;> simp_all [f]
  apply (logList_independent_iff _).mp
  convert ((hl.comp f hi).restrictScalars (algebraMap ℚ qbar).injective).linearIndependent using 1
  funext i
  cases i <;> rfl

theorem logs_iff_multiplicative {z : ι → ℂ} (ha : ∀ i, z i ∈ qbar)
    (hπ : piC ∈ F) (hle : F ≤ zetaConstants) :
    AlgebraicIndependent F (fun i => log (z i)) ↔ MultiplicativelyIndependent z := by
  refine ⟨multiplicative_of_logs hπ,fun h => ?_⟩
  exact (independent_over_zetaConstants (fun i => mem_algebraicClosure_iff.mp (ha i))
    h (fun _ => none)).mono_base hle

theorem algebraic_log_mem_F1 {z : ℂ} (h : z ∈ qbar) : log z ∈ F1 := by
  by_cases hz : z = 0
  · simp [hz]
  exact log_mem_F1_of_exp (by rw [exp_log hz]; exact h)

variable {x : ι → ℝ} (hx : ∀ i, 1 < x i) (ha : ∀ i, (x i : ℂ) ∈ qbar)

include hx ha

theorem independent_lips_over_iff (hπ : piC ∈ F) (hle : F ≤ F1) :
    AlgebraicIndependent F (lips x) ↔
      AlgebraicIndependent F (fun i => log (x i)) ∧
      AlgebraicIndependent F1 (fun i => li2 (x i)) := by
  refine ⟨fun h => ⟨logs_of_lips hx hπ h,lower_of_lips hx hπ degree_two_projection ha h⟩,?_⟩
  rintro ⟨hg,hl⟩
  exact lips_of_lower hx hπ hle (fun i => algebraic_log_mem_F1 (ha i)) hg hl

theorem pi_lips_iff :
    AlgebraicIndependent qbar (Sum.elim (fun _ : Unit => piC) (lips x)) ↔
      MultiplicativelyIndependent (fun i => (x i : ℂ)) ∧
      AlgebraicIndependent F1 (fun i => li2 (x i)) := by
  have hpi : piC ∈ piField := subset_adjoin _ _ (mem_singleton _)
  have hle : piField ≤ F1 := adjoin_le_iff.mpr (singleton_subset_iff.mpr piC_mem_F1)
  have hp : AlgebraicIndependent qbar (fun _ : Unit => piC) :=
    algebraicIndependent_unique_type_iff.mpr piC_transcendental
  rw [ai_sum_iff, and_iff_right hp, range_unique]
  exact (independent_lips_over_iff hx ha hpi hle).trans
    (and_congr_left' (logs_iff_multiplicative ha hpi piField_le_zetaConstants))

end Li2Project
