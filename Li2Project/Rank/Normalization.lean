module

public import Li2Project.Rank.LogFunctional
public import Li2Project.Rank.SymbolFamily
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-! After removing the logarithmic correction and the weight, all
derivations factor through the symbol. This includes derivations
which move π, G or arbitrary prime logarithms. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence IntermediateField Set

theorem logAbs_mem_logField (q : ℚ) : logAbs q ∈ logField := by
  rw [logAbs_sum (Finset.Subset.refl _)]
  apply logField.sum_mem
  intro p _
  rw [Rat.smul_def, Rat.cast_intCast]
  exact logField.mul_mem (logField.intCast_mem _)
    (subset_adjoin _ _ (mem_range_self (some p)))

theorem pi_mem_logField : piC ∈ logField := subset_adjoin _ _ (mem_range_self none)

theorem correction_mem_logField (b : Bool) (q : ℚ) : logCorrection b q ∈ logField := by
  have hI : Complex.I ∈ logField := logField.algebraMap_mem
    ⟨Complex.I, mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic⟩
  have h := logField.mul_mem pi_mem_logField hI
  apply logField.mul_mem (logAbs_mem_logField _)
  apply logField.add_mem (logField.div_mem (logAbs_mem_logField _) (by simp))
  unfold lipTerm
  split_ifs
  · exact logField.neg_mem h
  · exact h
  · exact logField.zero_mem

namespace Rank

theorem Fixes.normalized {D : CDer} (h : Fixes D) (q : ℚ) :
    D (normalizedRogers q) = D (li2 q) / piC ^ 2 := by
  have e : D (logCorrection false q) = 0 :=
    (logField_le_constField.mpr h) (correction_mem_logField false q)
  rw [deriv_normalized h.pi, rogers, map_add, e, add_zero]

theorem subtract_prime_directions (E : Nat.Primes → CDer) (hE : ∀ p, PrimeDirection p (E p))
    {D : CDer} (h : D piC = 0) :
    ∃ f : (Nat.Primes → ℂ) →ₗ[ℂ] ℂ, Fixes (D - CDer.combine f E) := by
  obtain ⟨f,hf⟩ := Fields.exists_linearMap (Pi.linearIndependent_single_one Nat.Primes ℂ)
    (fun p => D (base (some p)))
  refine ⟨f, ?_⟩
  rintro (_ | p)
  · change D piC - CDer.combine f E piC = 0
    rw [CDer.combine_apply, show (fun p => E p piC) = 0 from funext fun p => (hE p).1,
      map_zero, h, sub_zero]
  · have e : (fun r => E r (base (some p))) = Pi.single p (1 : ℂ) := by
      funext r
      rw [(hE r).2, Pi.single_apply]
    rw [Derivation.sub_apply, CDer.combine_apply, e, hf, sub_self]

variable (a : SymbolFamily (fun q : ℚ => li2 q) liSymbol)
  (act : ∀ p, ∃ E, PrimeAction p E)

include a act in
theorem normalized_of_pi_fixed {D : CDer} (h : D piC = 0) :
    ∃ L : SymbolSpace →ₗ[ℚ] ℂ, ∀ q, D (normalizedRogers q) = L (liSymbol q) := by
  choose E hE using act
  choose P hP using fun p => prime_functional (hE p)
  obtain ⟨f,hf⟩ := subtract_prime_directions E (fun p => (hE p).1) h
  obtain ⟨M,hM⟩ := a.factor _ (logField_le_constField.mpr hf)
  refine ⟨(piC^2)⁻¹ • M + (f.restrictScalars ℚ).comp (LinearMap.pi P), fun q => ?_⟩
  have e := hf.normalized q
  rw [hM, Derivation.sub_apply, CDer.combine_apply] at e
  rw [sub_eq_iff_eq_add.mp e, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    div_eq_inv_mul, LinearMap.comp_apply]
  exact congrArg (_ + ·) (congrArg f (funext fun p => hP p q))

include a act in
theorem normalized_of_weight (w : ∃ W, WeightAction W) (D : CDer) :
    ∃ L : SymbolSpace →ₗ[ℚ] ℂ, ∀ q, D (normalizedRogers q) = L (liSymbol q) := by
  obtain ⟨W,hW⟩ := w
  let c := D piC / (-2 * piC)
  have h : (D - c • W) piC = 0 := by
    change D piC - c * W piC = 0
    rw [hW.1, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) piC_ne_zero), sub_self]
  obtain ⟨L,hL⟩ := normalized_of_pi_fixed a act h
  refine ⟨L, fun q => ?_⟩
  rw [← hL, Derivation.sub_apply, Derivation.smul_apply, hW.normalized_fixed, smul_zero,
    sub_zero]

include a act in
theorem normalized_family_of_weight (w : ∃ W, WeightAction W) :
    SymbolFamily normalizedRogers liSymbol ⊥ := by
  refine ⟨fun D _ => normalized_of_weight a act w D, fun L => ?_⟩
  obtain ⟨D,hD,e⟩ := a.realize ((piC^2) • L)
  have hf : Fixes D := logField_le_constField.mp
    (logField_le_pair.trans hD)
  refine ⟨D,hD,fun q => ?_⟩
  rw [hf.normalized, e, LinearMap.smul_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ (pow_ne_zero _ piC_ne_zero)]

end Rank
end Li2Project
