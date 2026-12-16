module

public import Li2Project.Orbit.PrimeAction

/-! Reduction of T2 and T3 to the action of simultaneous prime derivations. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence

theorem piPair_of_prime_action {q : ℚ} (h0 : q ≠ 0) (h1 : q ≠ 1)
    {p : Nat.Primes} (hv : vp p q ≠ 0) (hπ : Transcendental qbar piC)
    {D : CDer} (hd : PrimeAction p D) :
    AlgebraicIndependent qbar (piPair (li2 q)) := by
  apply piPair_of_derivation hπ D hd.1.1
  rw [hd.2 q h0 h1]
  exact mul_ne_zero (Int.cast_ne_zero.mpr hv)
    (logB_ne_zero (by exact_mod_cast h0) (by exact_mod_cast h1))

theorem t2_of_prime_action (hπ : Transcendental qbar piC)
    (act : ∀ p, ∃ D, PrimeAction p D) : T2 := by
  intro q h0 h1 hm
  obtain ⟨p, hv⟩ := exists_vp_ne_zero h0 h1 hm
  obtain ⟨D, hd⟩ := act p
  have ht := piPair_of_prime_action h0 h1 hv hπ hd
  exact ⟨ht, piPair_upper_rat ht⟩

theorem commutator_family {D E : CDer} (hD : PrimeAction twoPrime D)
    {p : OddPrime} (hE : PrimeAction p.val E) (s : OddPrime) :
    ⁅D, E⁆ (family (.inr s)) = if p = s then (diagValue s : ℂ) else 0 := by
  have h := hD.commutator hE (reciprocal_pos s).ne' (reciprocal_lt_one s).ne
  rw [commCoeff_reciprocal] at h
  simpa [reciprocal, family, apply_ite (Int.cast : ℤ → ℂ)] using h

theorem t3_of_prime_action (hb : AlgebraicIndependent qbar base)
    (act : ∀ p, ∃ D, PrimeAction p D) : T3 := by
  obtain ⟨D, hD⟩ := act twoPrime
  apply independent_sum_of_derivations hb
  intro p
  obtain ⟨E, hE⟩ := act p.val
  refine ⟨⁅D, E⁆, hD.1.commutator_base hE.1, ?_, ?_⟩
  · change ⁅D, E⁆ (family (.inr p)) ≠ 0
    rw [commutator_family hD hE, ite_eq_left rfl]
    exact_mod_cast (diagValue_pos p).ne'
  · intro s hne
    change ⁅D, E⁆ (family (.inr s)) = 0
    rw [commutator_family hD hE, ite_eq_right hne.symm]

end Li2Project
