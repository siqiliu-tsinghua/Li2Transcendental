module

public import Li2Project.Arithmetic.Symbol
public import Li2Project.Conditional.Joint

/-! Rational symbols evaluate on pairs of prime derivations. Either lip
of the cut gives the same commutator, even with different choices at
different indices. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence IntermediateField

variable {p r : Nat.Primes} {D E : CDer}

theorem PrimeDirection.commutator_log (hd : PrimeDirection p D) (he : PrimeDirection r E)
    {q : ℚ} (hq : q ≠ 0) : ⁅D,E⁆ (Complex.log q) = 0 := by
  rw [Derivation.commutator_apply, hd.log_rat hq, he.log_rat hq, D.map_intCast,
    E.map_intCast, sub_zero]

theorem PrimeAction.commutator_upper (hd : PrimeAction p D) (he : PrimeAction r E)
    {q : ℚ} (h0 : q ≠ 0) (h1 : q ≠ 1) :
    ⁅D,E⁆ (upper q) = (commCoeff p r q : ℂ) := by
  rw [← hd.commutator he h0 h1]
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [upper_off_cut (z := (q : ℂ)) (by intro _; simp; exact_mod_cast h)]
  have hx : 1 < (q : ℝ) := by exact_mod_cast h
  have hq : (q : ℂ) = ((q : ℝ) : ℂ) := by simp
  have hπ : ⁅D,E⁆ piC = 0 := hd.1.commutator_base he.1 none
  apply sub_eq_zero.mp
  rw [← map_sub, hq, jump_on_cut hx, Complex.ofReal_log (zero_le_one.trans hx.le), ← hq]
  simp only [Derivation.leibniz, deriv_two, deriv_I, hπ, hd.1.commutator_log he.1 h0,
    smul_zero, add_zero]

theorem PrimeAction.symbol (hd : PrimeAction p D) (he : PrimeAction r E)
    (b : Bool) (q : ℚ) : ⁅D,E⁆ (ratValue b q) = (liSymbol q (p,r) : ℂ) := by
  by_cases h0 : q = 0
  · simp [h0, ratValue]
  by_cases h1 : q = 1
  · have hπ : ⁅D,E⁆ piC = 0 := hd.1.commutator_base he.1 none
    have h6 : ⁅D,E⁆ 6 = 0 := by simpa using (⁅D,E⁆).map_natCast 6
    have h1' : upper 1 = li2 1 := by simp [upper, piC]
    simp [h1, ratValue, h1', Derivation.leibniz_div, Derivation.leibniz, pow_two, hπ, h6]
  · unfold ratValue liSymbol
    simp only [Rat.cast_intCast]
    split
    · exact hd.commutator_upper he h0 h1
    · exact hd.commutator he h0 h1

theorem PrimeVelocity.commutator_pairLogs (hd : PrimeVelocity p D) (he : PrimeVelocity r E)
    (i : Option Unit ⊕ Nat.Primes) : ⁅D,E⁆ (pairLogs i) = 0 := by
  cases i with
  | inl i =>
    change ⁅D,E⁆ (piPair catalan i) = 0
    rw [Derivation.commutator_apply, hd.pair_fixed, he.pair_fixed, map_zero, map_zero, sub_zero]
  | inr i => exact hd.1.commutator_base he.1 (some i)

variable {ι : Type*}

/-- The rank argument also works for arbitrary rational linear combinations. -/
theorem independent_of_commutator_values {x : ι → ℂ} {v : ι → PrimePair → ℚ}
    (hl : AlgebraicIndependent qbar pairLogs) (hv : LinearIndependent ℚ v)
    (h : ∀ j : PrimePair, ∃ F : CDer, (∀ u, F (pairLogs u) = 0) ∧
      ∀ i, F (x i) = (v i j : ℂ)) :
    AlgebraicIndependent qbar (Sum.elim pairLogs x) := by
  choose F hF he using h
  apply ai_sum_iff.mpr
  refine ⟨hl, CDer.algebraicIndependent_of_linearIndependent (dd := F) ?_ ?_⟩
  · intro j
    apply adjoin_le_iff.mpr
    rintro _ ⟨u, rfl⟩
    exact hF j u
  · simp only [he]
    exact independent_rat_coordinates hv

theorem independent_of_velocity_symbols (hl : AlgebraicIndependent qbar pairLogs)
    (vel : ∀ p, ∃ D, PrimeVelocity p D)
    (q : ι → ℚ) (above : ι → Bool) (h : LinearIndependent ℚ (liSymbol ∘ q)) :
    AlgebraicIndependent qbar (Sum.elim pairLogs fun i => ratValue (above i) (q i)) := by
  apply independent_of_commutator_values hl h
  rintro ⟨p, r⟩
  obtain ⟨D, hd⟩ := vel p
  obtain ⟨E, he⟩ := vel r
  exact ⟨⁅D,E⁆, hd.commutator_pairLogs he, fun _ =>
    hd.toAction.symbol he.toAction _ _⟩

lemma PrimeAction.symbol_combination (hd : PrimeAction p D) (he : PrimeAction r E)
    (q : ι → ℚ) (above : ι → Bool) (a : ι →₀ ℚ) :
    ⁅D,E⁆ (Finsupp.linearCombination ℚ (fun i => ratValue (above i) (q i)) a) =
      (Finsupp.linearCombination ℚ (liSymbol ∘ q) a (p,r) : ℚ) := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Derivation.map_smul, hd.symbol he]
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
    Rat.cast_sum, Rat.cast_mul, Rat.smul_def]

theorem combinations_of_velocity_symbols {κ : Type*} (hl : AlgebraicIndependent qbar pairLogs)
    (vel : ∀ p, ∃ D, PrimeVelocity p D) (q : ι → ℚ) (above : ι → Bool)
    (a : κ → ι →₀ ℚ)
    (h : LinearIndependent ℚ (fun k => Finsupp.linearCombination ℚ (liSymbol ∘ q) (a k))) :
    AlgebraicIndependent qbar (Sum.elim pairLogs fun k =>
      Finsupp.linearCombination ℚ (fun i => ratValue (above i) (q i)) (a k)) := by
  apply independent_of_commutator_values hl h
  rintro ⟨p, r⟩
  obtain ⟨D, hd⟩ := vel p
  obtain ⟨E, he⟩ := vel r
  exact ⟨⁅D,E⁆, hd.commutator_pairLogs he, fun _ =>
    hd.toAction.symbol_combination he.toAction _ _ _⟩

end Li2Project
