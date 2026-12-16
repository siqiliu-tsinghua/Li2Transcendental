module

public import Li2Project.Arithmetic.Symbol

/-! For a single rational input the vanishing of the alternating symbol
can be decided exactly, using the ultrametric inequality. -/

public section

namespace Li2Project

attribute [local instance] primeValFact

theorem vp_complement {p : Nat.Primes} {q : ℚ} (h0 : q ≠ 0) (h1 : q ≠ 1)
    (hp : vp p q ≠ 0) : vp p (1 - q) = min 0 (vp p q) := by
  unfold vp at *
  rw [sub_eq_add_neg, padicValRat.add_eq_min (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr h1.symm)
    one_ne_zero (neg_ne_zero.mpr h0) (by simpa using hp.symm)]
  simp

private theorem unit_of_vp_zero {q : ℚ} (h : q ≠ 0) (hv : ∀ p, vp p q = 0) :
    q = 1 ∨ q = -1 := by
  by_contra! hn
  obtain ⟨p,hp⟩ := exists_vp_ne_zero h hn.1 hn.2
  exact hp (hv p)

/-- The only rational arguments for which all the two-prime
commutators vanish. This includes the two degenerate endpoints. -/
theorem liSymbol_eq_zero_iff (q : ℚ) :
    liSymbol q = 0 ↔ q = 0 ∨ q = 1 ∨ q = -1 ∨ q = 1/2 ∨ q = 2 := by
  constructor
  · intro h
    by_cases h0 : q = 0
    · exact .inl h0
    by_cases h1 : q = 1
    · exact .inr (.inl h1)
    by_cases hm : q = -1
    · exact .inr (.inr (.inl hm))
    right; right; right
    have hc : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    obtain ⟨p, hp⟩ := exists_vp_ne_zero h0 h1 hm
    have he (r : Nat.Primes) : vp p q * vp r (1 - q) = vp r q * vp p (1 - q) := by
      have e := congrFun h (p,r)
      simpa only [liSymbol, Pi.zero_apply, Int.cast_eq_zero, commCoeff, sub_eq_zero] using e
    rcases lt_or_gt_of_ne hp with hl | hg
    · have hv (r : Nat.Primes) : vp r ((1 - q) / q) = 0 := by
        rw [div_eq_mul_inv, vp_mul r hc (inv_ne_zero h0), vp_inv, ← sub_eq_add_neg,
          sub_eq_zero]
        apply mul_left_cancel₀ hp
        rw [he, vp_complement h0 h1 hp, min_eq_right hl.le, mul_comm]
      rcases unit_of_vp_zero (div_ne_zero hc h0) hv with hu | hu <;>
        rw [div_eq_iff h0] at hu
      · left; linarith
      · linarith
    · have hv (r : Nat.Primes) : vp r (1 - q) = 0 := by
        apply mul_left_cancel₀ hp
        rw [he, vp_complement h0 h1 hp, min_eq_left hg.le, mul_zero, mul_zero]
      rcases unit_of_vp_zero hc hv with hu | hu
      · exact (h0 (by linarith)).elim
      · right; linarith
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · exact liSymbol_zero
    · exact liSymbol_one
    · ext p
      simp [liSymbol, commCoeff, vp]
    · ext p
      rw [liSymbol, commCoeff, show (1 : ℚ) - 1/2 = 1/2 by norm_num,
        mul_comm, sub_self, Int.cast_zero]
      rfl
    · ext p
      simp [liSymbol, commCoeff, show (1 : ℚ) - 2 = -1 by norm_num, vp]

end Li2Project
