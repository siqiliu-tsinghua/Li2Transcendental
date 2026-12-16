module

public import Li2Project.Arithmetic.PrimeSelection

/-! A single choice of arguments, indexed by increasing prime pairs,
whose restrictions are bases at all finite denominator bounds. -/

public noncomputable section

namespace Li2Project
open PrimeSlice

private def lowerPrime (u : OrderedPrimes) : Below u.val.2 :=
  ⟨u.val.1, (mem_below ..).mpr u.property⟩

/-- The corresponding numerator is chosen by basis extension.
The denominator is the second prime. -/
def primeArgument (u : OrderedPrimes) : ℚ :=
  (enumerate u.val.2 (lowerPrime u)).val

theorem primeArgument_mem (u : OrderedPrimes) : primeArgument u ∈ points u.val.2 :=
  chosen_subset _ (enumerate _ (lowerPrime u)).property

theorem primeArgument_bounds (u : OrderedPrimes) : 0 < primeArgument u ∧ primeArgument u < 1 := by
  obtain ⟨a,ha,hl,he⟩ := primeArgument_mem u
  rw [he]
  have hp : 0 < (u.val.2.val : ℚ) := by exact_mod_cast u.val.2.property.pos
  exact ⟨div_pos (by exact_mod_cast ha) hp, (div_lt_one hp).mpr (by exact_mod_cast hl)⟩

theorem primeArgument_covers {p : Nat.Primes} {q : ℚ} (h : q ∈ seed p) :
    ∃ u : OrderedPrimes, u.val.2 = p ∧ primeArgument u = q := by
  obtain ⟨r,he⟩ := (enumerate p).surjective ⟨q,seed_chosen p h⟩
  exact ⟨⟨(r.val,p), lt r⟩, rfl, congrArg Subtype.val he⟩

theorem primeArgument_reciprocal (s : OddPrime) :
    ∃ u : OrderedPrimes, u.val.2 = s.val ∧ primeArgument u = reciprocal s :=
  primeArgument_covers (.inl ⟨s,rfl,rfl⟩)

theorem primeArgument_ratio (x : PrimeRatio) :
    ∃ u : OrderedPrimes, u.val.2 = x.den.val ∧ primeArgument u = x.arg :=
  primeArgument_covers (.inr ⟨x,rfl,rfl⟩)

private def pick (u : OrderedPrimes) : SymbolSpace →ₗ[ℚ] ℚ :=
  ((basis u.val.2).coord (enumerate _ (lowerPrime u))).comp (project u.val.2)

private theorem pick_self (u : OrderedPrimes) :
    pick u (liSymbol (primeArgument u)) = 1 := by
  let i := enumerate u.val.2 (lowerPrime u)
  change (basis u.val.2).coord i (row u.val.2 i.val) = 1
  rw [← basis_eq, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp

private theorem pick_other {u v : OrderedPrimes} (h : v.val.2.val ≤ u.val.2.val) (hv : v ≠ u) :
    pick u (liSymbol (primeArgument v)) = 0 := by
  rcases h.eq_or_lt with he|hl
  · rcases u with ⟨⟨a,p⟩,ha⟩
    rcases v with ⟨⟨b,q⟩,hb⟩
    have hp : q = p := Subtype.ext he
    subst q
    let r : Below p := ⟨a, (mem_below ..).mpr ha⟩
    let s : Below p := ⟨b, (mem_below ..).mpr hb⟩
    have hne : enumerate p s ≠ enumerate p r := by
      intro e
      have hba : b = a := congrArg Subtype.val ((enumerate p).injective e)
      exact hv (Subtype.ext (Prod.ext hba rfl))
    change (basis p).coord (enumerate p r) (row p (enumerate p s).val) = 0
    rw [← basis_eq, Module.Basis.coord_apply, Module.Basis.repr_self]
    simp [hne.symm]
  · change (basis u.val.2).coord _ (row u.val.2 (primeArgument v)) = 0
    rw [row_lower hl (primeArgument_mem v), map_zero]

theorem primeArgument_independent : LinearIndependent ℚ (liSymbol ∘ primeArgument) := by
  refine linearIndependent_iff'.mpr fun S c hc i hi => ?_
  by_contra hn
  let T := S.filter (fun j => c j ≠ 0)
  have ht : i ∈ T := Finset.mem_filter.mpr ⟨hi,hn⟩
  obtain ⟨u,hu,hmax⟩ := T.exists_max_image (fun j => j.val.2.val) ⟨i,ht⟩
  obtain ⟨hus,hcu⟩ := Finset.mem_filter.mp hu
  have he := congrArg (pick u) hc
  simp only [map_sum, map_smul, map_zero, smul_eq_mul, Function.comp_apply] at he
  rw [Finset.sum_eq_single_of_mem u hus, pick_self, mul_one] at he
  · exact hcu he
  · intro j hj hne
    by_cases hz : c j = 0
    · rw [hz, zero_mul]
    · rw [pick_other (hmax j (Finset.mem_filter.mpr ⟨hj,hz⟩)) hne, mul_zero]

def boundedPairs (N : ℕ) : pairsThrough N ↪ OrderedPrimes where
  toFun u := ⟨u.val, (mem_pairsThrough.mp u.property).1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun v : OrderedPrimes => v.val) h)

theorem primeArgument_span (N : ℕ) :
    Submodule.span ℚ (Set.range ((liSymbol ∘ primeArgument) ∘ boundedPairs N)) =
      primeSymbolSpan N := by
  let : Module.Finite ℚ (primeSymbolSpan N) := by
    rw [primeSymbolSpan_eq_coordSpan, coordSpan]
    exact Module.Finite.span_of_finite ℚ (Set.finite_range _)
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    obtain ⟨a,ha,hp,he⟩ := primeArgument_mem (boundedPairs N u)
    simp only [Function.comp_apply, he]
    exact liSymbol_mem_primeSymbolSpan u.val.2.property (mem_pairsThrough.mp u.property).2 ha hp
  · rw [finrank_span_eq_card (primeArgument_independent.comp _ (boundedPairs N).injective),
      Fintype.card_coe, card_pairsThrough, finrank_primeSymbolSpan]

end Li2Project
