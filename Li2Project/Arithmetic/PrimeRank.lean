module

public import Li2Project.Arithmetic.Wedge
public import Mathlib.NumberTheory.PrimeCounting

/-! The exact dimension of the symbol span up to a denominator bound. -/

@[expose] public noncomputable section

namespace Li2Project

def primesThrough (N : ℕ) : Finset Nat.Primes :=
  (Finset.range (N+1)).subtype Nat.Prime

def pairsThrough (N : ℕ) : Finset PrimePair :=
  ((primesThrough N) ×ˢ (primesThrough N)).filter fun u => u.1.val < u.2.val

@[simp] theorem mem_primesThrough {N : ℕ} {p : Nat.Primes} :
    p ∈ primesThrough N ↔ p.val ≤ N := by
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)

theorem mem_pairsThrough {N : ℕ} {u : PrimePair} :
    u ∈ pairsThrough N ↔ u.1.val < u.2.val ∧ u.2.val ≤ N := by
  simp only [pairsThrough, Finset.mem_filter, Finset.mem_product, mem_primesThrough]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨Nat.le_trans (Nat.le_of_lt h.1) h.2,h.2⟩,h.1⟩⟩

theorem card_pairsThrough (N : ℕ) :
    (pairsThrough N).card = (Nat.primeCounting N).choose 2 := by
  let : LinearOrder Nat.Primes := inferInstanceAs (LinearOrder {p : ℕ // p.Prime})
  have h : (pairsThrough N).card = (primesThrough N).card.choose 2 :=
    Finset.card_product_filter_lt (s := primesThrough N)
  have hc : (primesThrough N).card = Nat.primeCounting N :=
    (Finset.card_subtype Nat.Prime (Finset.range (N+1))).trans
      (Nat.count_eq_card_filter_range Nat.Prime (N+1)).symm
  rw [h, hc]

def primeWedge (u : PrimePair) : SymbolSpace := vWedge u.1.val u.2.val

theorem primeWedge_eval {u v : PrimePair} (hu : u.1.val < u.2.val) (hv : v.1.val < v.2.val) :
    primeWedge u v = if u = v then 1 else 0 := by
  by_cases he : u = v
  · subst v
    have hn : u.1 ≠ u.2 := fun he => hu.ne (congrArg Subtype.val he)
    simp [primeWedge, vWedge, hn, hn.symm]
  have h₁ : ¬ (v.1 = u.1 ∧ v.2 = u.2) := fun h => he (Prod.ext h.1.symm h.2.symm)
  have h₂ : ¬ (v.2 = u.1 ∧ v.1 = u.2) := by
    rintro ⟨h₃,h₄⟩
    rw [h₃,h₄] at hv
    exact hu.not_ge hv.le
  rw [ite_eq_right he]
  simp only [primeWedge, vWedge, vp_prime]
  split_ifs <;> norm_num <;> tauto

theorem primeWedge_independent {ι : Type*} {u : ι → PrimePair} (hi : Function.Injective u)
    (h : ∀ i, (u i).1.val < (u i).2.val) : LinearIndependent ℚ (primeWedge ∘ u) := by
  refine linearIndependent_iff'.mpr fun s c hc i hsi => ?_
  have e := congrFun hc (u i)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Function.comp_apply] at e
  rw [Finset.sum_eq_single_of_mem i hsi, primeWedge_eval (h i) (h i),
    ite_eq_left rfl, mul_one] at e
  · exact e
  · intro j _ hn
    rw [primeWedge_eval (h j) (h i), ite_eq_right (hi.ne hn), mul_zero]

private theorem nat_wedge_left {W : Submodule ℚ SymbolSpace} {N : ℕ} {b : ℚ}
    (h : ∀ p : Nat.Primes, p.val ≤ N → vWedge p.val b ∈ W)
    {n : ℕ} (hn : n ≤ N) : vWedge n b ∈ W := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn' : 2 ≤ n
    · by_cases hp : n.Prime
      · exact h ⟨n,hp⟩ hn
      obtain ⟨x, y, hx, hy, he⟩ := (Nat.not_prime_iff_exists_mul_eq hn').mp hp
      have hxy : 0 < x*y := by omega
      have hx₀ := Nat.pos_of_mul_pos_right hxy
      have hy₀ := Nat.pos_of_mul_pos_left hxy
      rw [← he, Nat.cast_mul, vWedge_mul_left (by exact_mod_cast hx₀.ne')
        (by exact_mod_cast hy₀.ne')]
      exact W.add_mem (ih x hx (by omega)) (ih y hy (by omega))
    · have he : vWedge n b = 0 := by
        ext u
        rcases show n = 0 ∨ n = 1 by omega with rfl|rfl <;> simp [vWedge, vp]
      rw [he]
      exact W.zero_mem

def coordSpan (N : ℕ) : Submodule ℚ SymbolSpace :=
  Submodule.span ℚ (Set.range (fun u : pairsThrough N => primeWedge u))

theorem vWedge_mem_coordSpan {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    vWedge a b ∈ coordSpan N := by
  apply nat_wedge_left _ ha
  intro p hp
  rw [vWedge_swap]
  apply (coordSpan N).neg_mem
  apply nat_wedge_left _ hb
  intro r hr
  rcases lt_trichotomy r.val p.val with hl|he|hg
  · exact Submodule.subset_span (Set.mem_range.mpr
      ⟨⟨(r,p), mem_pairsThrough.mpr ⟨hl,hp⟩⟩, rfl⟩)
  · simp [he]
  · rw [vWedge_swap]
    exact (coordSpan N).neg_mem (Submodule.subset_span (Set.mem_range.mpr
      ⟨⟨(p,r), mem_pairsThrough.mpr ⟨hg,hr⟩⟩, rfl⟩))

theorem primeSymbolSpan_eq_coordSpan (N : ℕ) : primeSymbolSpan N = coordSpan N := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, _, hp, a, ha, hap, rfl⟩
    rw [liSymbol_fraction ha hap]
    have h₁ := hap.le.trans hp
    have h₂ := (Nat.sub_le p a).trans hp
    exact (coordSpan N).add_mem ((coordSpan N).sub_mem
      (vWedge_mem_coordSpan h₁ h₂) (vWedge_mem_coordSpan h₁ hp)) (vWedge_mem_coordSpan h₂ hp)
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    obtain ⟨h,hN⟩ := mem_pairsThrough.mp u.property
    exact vWedge_mem_primeSymbolSpan hN _ u.val.1.property.pos h

theorem finrank_primeSymbolSpan (N : ℕ) :
    Module.finrank ℚ (primeSymbolSpan N) = (Nat.primeCounting N).choose 2 := by
  have hi : LinearIndependent ℚ (fun u : pairsThrough N => primeWedge u) :=
    primeWedge_independent (u := Subtype.val) Subtype.val_injective
      (fun u => (mem_pairsThrough.mp u.property).1)
  rw [primeSymbolSpan_eq_coordSpan, coordSpan, finrank_span_eq_card hi, Fintype.card_coe,
    card_pairsThrough]

end Li2Project
