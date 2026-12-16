module

public import Li2Project.Arithmetic.Residue
public import Li2Project.Arithmetic.Symbol

/-! The rational symbols with prime denominator at most N span every
alternating prime coordinate with both primes at most N. -/

@[expose] public noncomputable section

namespace Li2Project

abbrev SymbolSpace := PrimePair → ℚ

def vWedge (a b : ℚ) (u : PrimePair) : ℚ :=
  (vp u.1 a : ℚ) * vp u.2 b - (vp u.2 a : ℚ) * vp u.1 b

theorem liSymbol_eq_wedge (q : ℚ) : liSymbol q = vWedge q (1-q) := by
  ext u
  simp [liSymbol, commCoeff, vWedge]

@[simp] theorem vWedge_same (x : ℚ) : vWedge x x = 0 := by
  ext
  simp [vWedge, mul_comm]

theorem vWedge_swap (x y : ℚ) : vWedge x y = -vWedge y x := by
  ext
  simp only [vWedge, Pi.neg_apply]
  ring

theorem vWedge_mul_left {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℚ) :
    vWedge (a*b) c = vWedge a c + vWedge b c := by
  ext
  simp only [vWedge, vp_mul _ ha hb, Pi.add_apply, Int.cast_add]
  ring

theorem vWedge_mul_right {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℚ) :
    vWedge c (a*b) = vWedge c a + vWedge c b := by
  rw [vWedge_swap, vWedge_mul_left ha hb, neg_add, ← vWedge_swap c a, ← vWedge_swap c b]

theorem liSymbol_fraction {a n : ℕ} (ha : 0 < a) (han : a < n) :
    liSymbol ((a : ℚ) / n) =
      vWedge a (n-a : ℕ) - vWedge a n + vWedge (n-a : ℕ) n := by
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (ha.trans han).ne'
  have h₁ : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have h₂ : ((n-a : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.sub_ne_zero_of_lt han
  rw [liSymbol_eq_wedge, one_sub_div hn, ← Nat.cast_sub han.le, div_eq_mul_inv,
    div_eq_mul_inv]
  ext
  simp only [vWedge, vp_mul _ h₁ (inv_ne_zero hn), vp_mul _ h₂ (inv_ne_zero hn),
    vp_inv, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_neg]
  ring

/-- Prime-denominator fractions from the open unit interval. -/
def primeSymbolSpan (N : ℕ) : Submodule ℚ SymbolSpace :=
  Submodule.span ℚ {v | ∃ p : ℕ, p.Prime ∧ p ≤ N ∧
    ∃ a : ℕ, 0 < a ∧ a < p ∧ v = liSymbol ((a : ℚ) / p)}

theorem liSymbol_mem_primeSymbolSpan {N p a : ℕ} (hp : p.Prime) (hN : p ≤ N)
    (ha : 0 < a) (h : a < p) : liSymbol ((a : ℚ) / p) ∈ primeSymbolSpan N :=
  Submodule.subset_span ⟨p, hp, hN, a, ha, h, rfl⟩

private theorem lower_pairs {W : Submodule ℚ SymbolSpace} {n : ℕ}
    (h : ∀ b < n, ∀ a : ℕ, 0 < a → a < b → vWedge a b ∈ W)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (han : a < n) (hbn : b < n) :
    vWedge a b ∈ W := by
  rcases lt_trichotomy a b with hl | he | hg
  · exact h b hbn a ha hl
  · simp [he]
  · rw [vWedge_swap]
    exact W.neg_mem (h a han b hb hg)

/-- The row at a prime p is generated modulo the lower rows.
A functional vanishing on the proposed generators gives a completely
additive function invariant under a ↦ p-a, so it vanishes on this row. -/
private theorem prime_row {N p : ℕ} (hp : p.Prime) (hN : p ≤ N)
    (low : ∀ a b : ℕ, 0 < a → 0 < b → a < p → b < p →
      vWedge a b ∈ primeSymbolSpan N)
    {u : ℕ} (hu : 0 < u) (hup : u < p) :
    vWedge u p ∈ primeSymbolSpan N := by
  let : Fact p.Prime := ⟨hp⟩
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  have h := (Submodule.mem_dualAnnihilator _).mp hφ
  refine Residue.vanishing (fun a => φ (vWedge a p)) ?_ ?_ u hu hup
  · intro a b ha hb _
    rw [Nat.cast_mul, vWedge_mul_left (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne'),
      map_add]
  · intro a ha hap
    have e := h _ (liSymbol_mem_primeSymbolSpan hp hN ha hap)
    have e' := h _ (low a (p-a) ha (Nat.sub_pos_of_lt hap) hap (by omega))
    rw [liSymbol_fraction ha hap, map_add, map_sub, e'] at e
    linarith

theorem vWedge_mem_primeSymbolSpan {N n : ℕ} (hn : n ≤ N)
    (a : ℕ) (ha : 0 < a) (han : a < n) : vWedge a n ∈ primeSymbolSpan N := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    have low (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (hun : u < n) (hvn : v < n) :
        vWedge u v ∈ primeSymbolSpan N :=
      lower_pairs (fun b hb => ih b hb (hb.le.trans hn)) hu hv hun hvn
    by_cases hp : n.Prime
    · exact prime_row hp hn low ha han
    obtain ⟨x, y, hx, hy, he⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
    have hxy : 0 < x*y := by omega
    have hx₀ := Nat.pos_of_mul_pos_right hxy
    have hy₀ := Nat.pos_of_mul_pos_left hxy
    rw [← he, Nat.cast_mul, vWedge_mul_right (by exact_mod_cast hx₀.ne')
      (by exact_mod_cast hy₀.ne')]
    exact (primeSymbolSpan N).add_mem (low a x ha hx₀ han hx) (low a y ha hy₀ han hy)

end Li2Project
