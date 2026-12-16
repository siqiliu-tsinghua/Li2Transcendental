module

public import Li2Project.Arithmetic.PrimeFraction

/-! Passing from prime denominators to all bounded denominators leaves
the symbol span unchanged, even if the list contains repeated fractions. -/

@[expose] public noncomputable section

namespace Li2Project

theorem card_primesThrough (N : ℕ) :
    (primesThrough N).card = Nat.primeCounting N :=
  (Finset.card_subtype Nat.Prime (Finset.range (N+1))).trans
    (Nat.count_eq_card_filter_range Nat.Prime (N+1)).symm

theorem vp_nat_lt {p : Nat.Primes} {n : ℕ} (hn : 0 < n) (hlt : n < p.val) :
    vp p (n : ℚ) = 0 := by
  rw [vp, padicValRat.of_nat, Int.ofNat_eq_zero, padicValNat.eq_zero_iff]
  exact Or.inr (Or.inr (fun h => hlt.not_ge (Nat.le_of_dvd hn h)))

theorem vp_fraction_le {a n : ℕ} (ha : 0 < a) (han : a < n)
    {p : Nat.Primes} (h : vp p ((a : ℚ) / n) ≠ 0) : p.val ≤ n := by
  by_contra! hlt
  have hn := ha.trans han
  rw [div_eq_mul_inv, vp_mul _ (by exact_mod_cast ha.ne')
    (inv_ne_zero (by exact_mod_cast hn.ne')), vp_inv, vp_nat_lt ha (han.trans hlt),
    vp_nat_lt hn hlt] at h
  simp at h

theorem fraction_mem_primeSymbolSpan {N a n : ℕ} (ha : 0 < a) (han : a < n) (hn : n ≤ N) :
    liSymbol ((a : ℚ) / n) ∈ primeSymbolSpan N := by
  have h : vWedge a (n-a : ℕ) ∈ primeSymbolSpan N := by
    rcases lt_trichotomy a (n-a) with hl|he|hg
    · exact vWedge_mem_primeSymbolSpan (by omega) a ha hl
    · rw [← he, vWedge_same]
      exact (primeSymbolSpan N).zero_mem
    · rw [vWedge_swap]
      exact (primeSymbolSpan N).neg_mem (vWedge_mem_primeSymbolSpan (by omega) _ (by omega) hg)
  rw [liSymbol_fraction ha han]
  exact (primeSymbolSpan N).add_mem ((primeSymbolSpan N).sub_mem h
    (vWedge_mem_primeSymbolSpan hn _ ha han))
    (vWedge_mem_primeSymbolSpan hn _ (by omega) (by omega))

/-- All pairs of natural numbers 0 < a < n ≤ N, without a coprimality condition. -/
abbrev ProperFractions (N : ℕ) :=
  (n : Fin (N+1)) × {a : Fin n.val // 0 < a.val}

private theorem card_numerators (n : ℕ) :
    Fintype.card {a : Fin n // 0 < a.val} = n - 1 := by
  cases n with
  | zero => simp
  | succ n =>
    have h (a : Fin (n+1)) : 0 < a.val ↔ ¬a = 0 := by
      rw [Nat.pos_iff_ne_zero, Fin.ext_iff]
      rfl
    simp_rw [h]
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]

open Finset in
/-- The table with prime denominators has p − 1 entries for each prime p ≤ N. -/
theorem FractionsThrough.card (N : ℕ) :
    Fintype.card (FractionsThrough N) =
      ∑ p ∈ range (N+1) with Nat.Prime p, (p-1) := by
  simp only [FractionsThrough, Fintype.card_sigma, card_numerators]
  rw [sum_coe_sort (primesThrough N) (fun p => p.val - 1)]
  exact sum_subtype_eq_sum_filter (s := range (N+1)) (p := Nat.Prime) (fun p => p - 1)

/-- Counting pairs 0 < a < n ≤ N retains every unreduced fraction. -/
theorem ProperFractions.card (N : ℕ) :
    Fintype.card (ProperFractions N) = N.choose 2 := by
  simp only [ProperFractions, Fintype.card_sigma, card_numerators]
  rw [Fin.sum_univ_eq_sum_range (fun n => n - 1)]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.add_sub_cancel, add_comm]

namespace ProperFractions
variable {N : ℕ}

def num (x : ProperFractions N) : ℕ := x.2.val.val
def den (x : ProperFractions N) : ℕ := x.1.val
def arg (x : ProperFractions N) : ℚ := (x.num : ℚ) / x.den

theorem pos (x : ProperFractions N) : 0 < x.num := x.2.property
theorem lt (x : ProperFractions N) : x.num < x.den := x.2.val.isLt
theorem le (x : ProperFractions N) : x.den ≤ N := Nat.le_of_lt_succ x.1.isLt

theorem span (N : ℕ) :
    Submodule.span ℚ (Set.range (liSymbol ∘ arg (N := N))) = primeSymbolSpan N := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact fraction_mem_primeSymbolSpan x.pos x.lt x.le
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,_,hp,a,ha,hl,rfl⟩
    let x : ProperFractions N := ⟨⟨p,Nat.lt_succ_of_le hp⟩, ⟨a,hl⟩, ha⟩
    exact Submodule.subset_span (Set.mem_range_self x)

theorem rank (N : ℕ) :
    symbolRank (arg (N := N)) = (Nat.primeCounting N).choose 2 := by
  rw [symbolRank, span, finrank_primeSymbolSpan]

end ProperFractions
end Li2Project
