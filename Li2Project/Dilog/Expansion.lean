module

public import Li2Project.Dilog.Rogers
public import Li2Project.Arithmetic.AllSymbols

/-! The selected prime-denominator values generate the field of
all rational dilogarithms. The coefficients of the linear expansion
are uniquely determined, modulo an additive constant from the base. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence IntermediateField Set

variable {ι : Type*} {F : IntermediateField qbar ℂ}
    (hlo : logField ≤ F) (hhi : F ≤ pairLogsField)
    (s : ι → ℚ) (b : ι → Bool) (q : ℚ) (u : Bool)

theorem normalized_residual_iff (c : ι →₀ ℚ) :
    IsAlgebraic ℚ (normalizedRogers q - Finsupp.linearCombination ℚ
      (normalizedRogers ∘ s) c) ↔ Finsupp.linearCombination ℚ (liSymbol ∘ s) c = liSymbol q := by
  rw [(normalized_symbol_family.residual q s).algebraic_rat_iff_zero,
    sub_eq_zero, eq_comm]

theorem normalized_unique_expansion :
    ∃! c : OrderedPrimes →₀ ℚ, IsAlgebraic ℚ (normalizedRogers q -
      Finsupp.linearCombination ℚ (normalizedRogers ∘ primeArgument) c) := by
  simp_rw [normalized_residual_iff]
  exact liSymbol_unique_expansion q

include hlo hhi

theorem ratValue_residual_iff (c : ι →₀ ℚ) :
    ratValue u q - Finsupp.linearCombination ℚ (fun i => ratValue (b i) (s i)) c ∈ F ↔
      Finsupp.linearCombination ℚ (liSymbol ∘ s) c = liSymbol q := by
  classical
  let y (j : Option ι) := j.elim q s
  let z (j : Option ι) := j.elim u b
  have h := ratValue_combination_mem_iff y z hlo hhi
    (Finsupp.single none 1 - c.mapDomain some)
  rw [map_sub, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    one_smul, one_smul, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain,
    sub_eq_zero, eq_comm] at h
  exact h

theorem ratValue_unique_expansion :
    ∃! c : OrderedPrimes →₀ ℚ, ratValue u q -
      Finsupp.linearCombination ℚ (fun i => li2 (primeArgument i)) c ∈ F := by
  obtain ⟨c,e,hc⟩ := liSymbol_unique_expansion q
  have h := ratValue_residual_iff hlo hhi primeArgument (fun _ => false) q u
  exact ⟨c,(h c).mpr e,fun d hd => hc d ((h d).mp hd)⟩

theorem algebraic_adjoin_ratValue_iff :
    IsAlgebraic (adjoin F (range fun i => ratValue (b i) (s i))) (ratValue u q) ↔
      liSymbol q ∈ Submodule.span ℚ (range (liSymbol ∘ s)) := by
  let y (j : Option ι) := j.elim q s
  let z (j : Option ι) := j.elim u b
  have e := algebraic_iff_symbol_span y z hlo hhi (range some) none
  rw [← range_comp, ← range_comp] at e
  exact e

theorem mem_adjoin_ratValue_iff :
    ratValue u q ∈ adjoin F (range fun i => ratValue (b i) (s i)) ↔
      liSymbol q ∈ Submodule.span ℚ (range (liSymbol ∘ s)) := by
  let K := adjoin F (range fun i => ratValue (b i) (s i))
  constructor
  · intro h
    exact (algebraic_adjoin_ratValue_iff hlo hhi s b q u).mp
      (isAlgebraic_algebraMap (A := ℂ) (⟨_,h⟩ : K))
  · intro h
    rw [← Finsupp.range_linearCombination] at h
    obtain ⟨c,hc⟩ := h
    have he := (ratValue_residual_iff hlo hhi s b q u c).mpr hc
    have hg : Finsupp.linearCombination ℚ (fun i => ratValue (b i) (s i)) c ∈ K := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      apply K.sum_mem
      intro i _
      rw [Rat.smul_def]
      exact K.mul_mem (K.algebraMap_mem (algebraMap ℚ F (c i)))
        (subset_adjoin F _ (mem_range_self i))
    rw [← sub_add_cancel (ratValue u q)
      (Finsupp.linearCombination ℚ (fun i => ratValue (b i) (s i)) c)]
    exact K.add_mem (K.algebraMap_mem (⟨_,he⟩ : F)) hg

theorem adjoin_all_rationals :
    adjoin F (range fun x : Bool × ℚ => ratValue x.1 x.2) =
      adjoin F (range fun i => li2 (primeArgument i)) := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨⟨u,q⟩,rfl⟩
    exact (mem_adjoin_ratValue_iff hlo hhi primeArgument (fun _ => false) q u).mpr
      (liSymbol_mem_primeArgument q)
  · apply adjoin.mono
    rintro _ ⟨i,rfl⟩
    exact ⟨(false,primeArgument i),rfl⟩

end Li2Project
