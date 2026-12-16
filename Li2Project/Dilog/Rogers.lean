module

public import Li2Project.Dilog.Rank
public import Li2Project.Rank.Normalization
public import Li2Project.Rank.Relations
import Li2Project.Orbit.Derivations

/-! Relations of the normalized Rogers dilogarithms over the algebraic
numbers. For the original values, a vanishing symbol gives a sum of
logarithmic products and an algebraic multiple of π². -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence IntermediateField Set

theorem normalized_symbol_family : SymbolFamily normalizedRogers liSymbol ⊥ :=
  Rank.normalized_family_of_weight (rational_symbol_family id (fun _ => false))
    prime_action weight_realization

theorem normalized_functional (D : CDer) :
    ∃ L : SymbolSpace →ₗ[ℚ] ℂ, ∀ q, D (normalizedRogers q) = L (liSymbol q) :=
  normalized_symbol_family.factor D bot_le

theorem normalized_algebraic_iff (q : ℚ) :
    IsAlgebraic ℚ (normalizedRogers q) ↔ liSymbol q = 0 :=
  normalized_symbol_family.algebraic_rat_iff_zero q

variable {ι : Type*} (q : ι → ℚ) (b : ι → Bool)

theorem normalized_independent_iff :
    AlgebraicIndependent qbar (normalizedRogers ∘ q) ↔ LinearIndependent ℚ (liSymbol ∘ q) := by
  rw [Algebra.IsAlgebraic.algebraicIndependent_iff qbar (⊥ : IntermediateField qbar ℂ)]
  exact (normalized_symbol_family.comp q).independent_iff le_rfl bot_le

theorem normalized_combination_iff (c : ι →₀ ℚ) :
    IsAlgebraic ℚ (Finsupp.linearCombination ℚ (normalizedRogers ∘ q) c) ↔
      Finsupp.linearCombination ℚ (liSymbol ∘ q) c = 0 :=
  ((normalized_symbol_family.comp q).combinations id).algebraic_rat_iff_zero c

theorem normalized_combination_eq (c : ι →₀ ℚ) :
    Finsupp.linearCombination ℚ (fun i => ratValue (b i) (q i)) c =
      piC ^ 2 * Finsupp.linearCombination ℚ (normalizedRogers ∘ q) c -
        Finsupp.linearCombination ℚ (fun i => logCorrection (b i) (q i)) c := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, ratValue_eq_normalized,
    Function.comp_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Rat.smul_def]
  ring

theorem symbol_zero_iff_relation (c : ι →₀ ℚ) :
    Finsupp.linearCombination ℚ (liSymbol ∘ q) c = 0 ↔
    ∃ a : qbar, Finsupp.linearCombination ℚ (fun i => ratValue (b i) (q i)) c =
      piC ^ 2 * a.val - Finsupp.linearCombination ℚ (fun i => logCorrection (b i) (q i)) c := by
  rw [← normalized_combination_iff, normalized_combination_eq q b,
    ← mem_algebraicClosure_iff]
  constructor
  · exact fun h => ⟨⟨_,h⟩,rfl⟩
  · rintro ⟨a,e⟩
    rw [mul_left_cancel₀ (pow_ne_zero _ piC_ne_zero) (sub_left_inj.mp e)]
    exact a.property

theorem correction_combination_mem (c : ι →₀ ℚ) :
    Finsupp.linearCombination ℚ (fun i => logCorrection (b i) (q i)) c ∈ logField := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply logField.sum_mem
  intro i _
  rw [Rat.smul_def]
  exact logField.mul_mem (logField.algebraMap_mem (algebraMap ℚ qbar (c i)))
    (correction_mem_logField _ _)

theorem ratValue_combination_mem_iff {F : IntermediateField qbar ℂ}
    (hlo : logField ≤ F) (hhi : F ≤ pairLogsField) (c : ι →₀ ℚ) :
    Finsupp.linearCombination ℚ (fun i => ratValue (b i) (q i)) c ∈ F ↔
      Finsupp.linearCombination ℚ (liSymbol ∘ q) c = 0 := by
  constructor
  · intro h
    apply (((rational_symbol_family q b).combinations id).algebraic_iff_zero hlo hhi c).mp
    exact isAlgebraic_algebraMap (A := ℂ) (⟨_,h⟩ : F)
  · intro h
    obtain ⟨a,e⟩ := (symbol_zero_iff_relation q b c).mp h
    rw [e]
    exact hlo (logField.sub_mem (logField.mul_mem (logField.pow_mem pi_mem_logField 2)
      (logField.algebraMap_mem a)) (correction_combination_mem q b c))

end Li2Project
