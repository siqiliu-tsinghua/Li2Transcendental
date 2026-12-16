module

public import Li2Project.Rank.Alternating
public import Li2Project.Arithmetic.Wedge

/-! Expand the alternating form on prime logarithms. A linear extension
from finitely supported functions avoids any need to sum an infinite series. -/

@[expose] public noncomputable section

namespace Li2Project.Rank
open OAI.NumberTheory.Transcendence Set

abbrev primeLog (p : Nat.Primes) : ℂ := base (some p)
abbrev unitPair (u : PrimePair) : SymbolSpace :=
  ⇑(Finsupp.single u (1 : ℚ))

private theorem extension (f : PrimePair → ℂ) :
    ∃ L : SymbolSpace →ₗ[ℚ] ℂ, ∀ u, L (unitPair u) = f u := by
  let i : (PrimePair →₀ ℚ) →ₗ[ℚ] SymbolSpace := Finsupp.lcoeFun
  have hi : LinearMap.ker i = ⊥ :=
    LinearMap.ker_eq_bot.mpr (fun _ _ h => DFunLike.coe_injective h)
  refine ⟨(Finsupp.linearCombination ℚ f).comp i.leftInverse, ?_⟩
  intro u
  change Finsupp.linearCombination ℚ f (i.leftInverse (i (Finsupp.single u 1))) = _
  rw [LinearMap.leftInverse_apply_of_inj hi, Finsupp.linearCombination_single, one_smul]

private theorem symbol_sum (q : ℚ) {S : Finset Nat.Primes}
    (hs : primeSupport q ⊆ S) (ht : primeSupport (1-q) ⊆ S) :
    liSymbol q = ∑ p ∈ S, ∑ r ∈ S, liSymbol q (p,r) • unitPair (p,r) := by
  funext ⟨p,r⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitPair, Finsupp.single_apply,
    Prod.mk.injEq]
  by_cases hp : p ∈ S
  · rw [Finset.sum_eq_single_of_mem p hp]
    · by_cases hr : r ∈ S
      · rw [Finset.sum_eq_single_of_mem r hr]
        · simp
        · intro j _ hj
          simp [hj]
      · have hv := vp_eq_zero_of_notMem (mt (@hs r) hr)
        have hw := vp_eq_zero_of_notMem (mt (@ht r) hr)
        rw [Finset.sum_eq_zero]
        · simp [liSymbol, commCoeff, hv, hw]
        · intro j hj
          simp [show j ≠ r by rintro rfl; contradiction]
    · intro i _ hi
      simp [hi]
  · have hv := vp_eq_zero_of_notMem (mt (@hs p) hp)
    have hw := vp_eq_zero_of_notMem (mt (@ht p) hp)
    rw [Finset.sum_eq_zero]
    · simp [liSymbol, commCoeff, hv, hw]
    · intro i hi
      simp [show i ≠ p by rintro rfl; contradiction]

private theorem lp_sum {q : ℚ} (hq : 0 < q) {S : Finset Nat.Primes}
    (hs : primeSupport q ⊆ S) : lp q = ∑ p ∈ S, (vp p q : ℚ) • primeLog p := by
  rw [lp, complex_log_rat_sum hq.ne' hs, ite_eq_right (not_lt.mpr hq.le), add_zero]
  simp [Rat.smul_def, primeLog]

variable {D : CDer} {B : Bilinear}

theorem Equations.functional (a : Equations B D) (h : Fixes D) :
    ∃ L : SymbolSpace →ₗ[ℚ] ℂ, ∀ q ∈ Ioo (0 : ℚ) 1, D (li2 (q : ℂ)) = L (liSymbol q) := by
  obtain ⟨M,hM⟩ := extension (fun u => B (primeLog u.2) (primeLog u.1))
  refine ⟨(1/2 : ℚ) • M, ?_⟩
  intro q hq
  let S := primeSupport q ∪ primeSupport (1-q)
  have hs : primeSupport q ⊆ S := Finset.subset_union_left
  have ht : primeSupport (1-q) ⊆ S := Finset.subset_union_right
  have e : 2 * D (li2 (q : ℂ)) = M (liSymbol q) := by
    rw [a.alternating h hq, symbol_sum q hs ht, lp_sum hq.1 hs,
      lp_sum (sub_pos.mpr hq.2) ht]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hM,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [liSymbol, commCoeff, Rat.smul_def]
    push_cast
    ring
  rw [LinearMap.smul_apply, ← e, Rat.smul_def]
  push_cast
  ring

end Li2Project.Rank
