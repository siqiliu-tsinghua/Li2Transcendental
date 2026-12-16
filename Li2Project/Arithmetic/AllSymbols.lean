module

public import Li2Project.Arithmetic.PrimeBasis

/-! The chosen symbols form a basis for the span of all rational symbols. -/

public noncomputable section

namespace Li2Project

theorem primeWedge_mem {u : PrimePair} (h : u.1.val < u.2.val) :
    primeWedge u ∈ Submodule.span ℚ (Set.range (liSymbol ∘ primeArgument)) := by
  have hs : primeWedge u ∈ primeSymbolSpan u.2.val :=
    vWedge_mem_primeSymbolSpan le_rfl _ u.1.property.pos h
  rw [← primeArgument_span] at hs
  exact Submodule.span_mono (Set.range_comp_subset_range _ _) hs

/-- An alternating matrix of finite support is a linear combination of
the selected symbols. Only strict upper triangular entries are needed. -/
theorem finite_alternating_mem {x : SymbolSpace} (hf : (Function.support x).Finite)
    (he : ∀ p r, x (p,r) = -x (r,p)) :
    x ∈ Submodule.span ℚ (Set.range (liSymbol ∘ primeArgument)) := by
  let S := hf.toFinset.filter (fun u => u.1.val < u.2.val)
  let y : SymbolSpace := ∑ u ∈ S, x u • primeWedge u
  have hsym (p r : Nat.Primes) : y (p,r) = -y (r,p) := by
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [primeWedge, vWedge]
    ring
  have hstrict (p r : Nat.Primes) (hpr : p.val < r.val) : y (p,r) = x (p,r) := by
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x (p,r) = 0
    · rw [hx]
      apply Finset.sum_eq_zero
      intro u hu
      have heq : u ≠ (p,r) := by
        intro e
        exact (hf.mem_toFinset.mp (Finset.mem_filter.mp hu).1) (e.symm ▸ hx)
      rw [primeWedge_eval (Finset.mem_filter.mp hu).2 hpr, ite_eq_right heq, mul_zero]
    · have hmem : (p,r) ∈ S := Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr hx,hpr⟩
      rw [Finset.sum_eq_single_of_mem (p,r) hmem, primeWedge_eval hpr hpr, ite_eq_left rfl,
        mul_one]
      intro u hu hu'
      rw [primeWedge_eval (Finset.mem_filter.mp hu).2 hpr, ite_eq_right hu', mul_zero]
  have hxy : x = y := by
    funext u
    rcases u with ⟨p,r⟩
    rcases lt_trichotomy p.val r.val with h|h|h
    · exact (hstrict p r h).symm
    · have hp : p = r := Subtype.ext h
      subst p
      linarith [hsym r r, he r r]
    · rw [he, hsym, hstrict r p h]
  rw [hxy]
  exact Submodule.sum_mem _ fun u hu =>
    Submodule.smul_mem _ _ (primeWedge_mem (Finset.mem_filter.mp hu).2)

theorem liSymbol_mem_primeArgument (q : ℚ) :
    liSymbol q ∈ Submodule.span ℚ (Set.range (liSymbol ∘ primeArgument)) := by
  apply finite_alternating_mem (liSymbol_support q)
  intro p r
  rw [liSymbol_eq_wedge]
  simp only [vWedge]
  ring

theorem primeArgument_span_all :
    Submodule.span ℚ (Set.range (liSymbol ∘ primeArgument)) =
      Submodule.span ℚ (Set.range liSymbol) := by
  refine le_antisymm (Submodule.span_mono (Set.range_comp_subset_range _ _))
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨q,rfl⟩
  exact liSymbol_mem_primeArgument q

theorem liSymbol_unique_expansion (q : ℚ) :
    ∃! c : OrderedPrimes →₀ ℚ,
      Finsupp.linearCombination ℚ (liSymbol ∘ primeArgument) c = liSymbol q := by
  have h := liSymbol_mem_primeArgument q
  rw [← Finsupp.range_linearCombination] at h
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc,fun _ h' => primeArgument_independent (h'.trans hc.symm)⟩

end Li2Project
