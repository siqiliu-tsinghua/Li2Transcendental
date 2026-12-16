module

public import Li2Project.Analysis.LogValuation
public import Li2Project.Conditional.Symbol

/-! A first derivative for either branch at a rational argument. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence

theorem star_logB_rat (q : ℚ) :
    star (logB q) = logB q + if 1 < q then 2 * piC * Complex.I else 0 := by
  have h := log_rat_branch (1 - q)
  rw [Rat.cast_sub, Rat.cast_one] at h
  rw [logB, h]
  simp only [sub_neg]
  split <;> simp [piC]
  ring

variable {p : Nat.Primes} {D : CDer} {q : ℚ}

theorem PrimeAction.upper_rat (hd : PrimeAction p D) (h0 : q ≠ 0) (h1 : q ≠ 1) :
    D (upper q) = vp p q * star (logB q) := by
  rw [star_logB_rat]
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [upper_off_cut (z := (q : ℂ)) (by intro _; simp; exact_mod_cast h),
      hd.2 q h0 h1, ite_eq_right h.not_gt, add_zero]
  have hx : 1 < (q : ℝ) := by exact_mod_cast h
  have hq : (q : ℂ) = ((q : ℝ) : ℂ) := by simp
  have he := jump_on_cut hx
  rw [← hq, Complex.ofReal_log (zero_le_one.trans hx.le), ← hq] at he
  rw [sub_eq_iff_eq_add.mp he, map_add, hd.2 q h0 h1, ite_eq_left h]
  simp only [Derivation.leibniz, hd.1.log_rat h0, hd.1.1, deriv_two, deriv_I, smul_eq_mul]
  ring

theorem PrimeAction.ratValue_eq (hd : PrimeAction p D) (b : Bool)
    (h0 : q ≠ 0) (h1 : q ≠ 1) :
    D (ratValue b q) = vp p q * (if b then star (logB q) else logB q) := by
  unfold ratValue
  split
  · exact hd.upper_rat h0 h1
  · exact hd.2 q h0 h1

theorem PrimeAction.ratValue_ne_zero_iff (hd : PrimeAction p D) (b : Bool) (q : ℚ) :
    D (ratValue b q) ≠ 0 ↔ vp p q ≠ 0 := by
  by_cases h0 : q = 0
  · simp [h0, ratValue, vp]
  by_cases h1 : q = 1
  · have h6 : D 6 = 0 := by simpa using D.map_natCast 6
    have e : upper 1 = li2 1 := by simp [upper, piC]
    simp [h1, ratValue, vp, e, Derivation.leibniz_div, Derivation.leibniz, pow_two, hd.1.1, h6]
  have hb : logB q ≠ 0 := logB_ne_zero (by exact_mod_cast h0) (by exact_mod_cast h1)
  rw [hd.ratValue_eq b h0 h1]
  split <;> simp [hb]

/-- Any simultaneous family of such prime directions can replace the
corresponding logarithms by rational dilogarithms, one per direction. -/
theorem independent_of_prime_diagonal {ι κ : Type*} {x : ι → ℂ}
    (hx : AlgebraicIndependent qbar x)
    (q : κ → ℚ) (b : κ → Bool) (p : κ → Nat.Primes)
    (hfix : ∀ i, ∃ D, PrimeAction (p i) D ∧ ∀ u, D (x u) = 0)
    (hne : ∀ i, vp (p i) (q i) ≠ 0)
    (hoff : ∀ i j, j ≠ i → vp (p i) (q j) = 0) :
    AlgebraicIndependent qbar (Sum.elim x fun i => ratValue (b i) (q i)) := by
  apply independent_sum_of_derivations hx
  intro i
  obtain ⟨D, hd, hf⟩ := hfix i
  refine ⟨D, hf, (hd.ratValue_ne_zero_iff _ _).mpr (hne i), ?_⟩
  intro j h
  exact not_not.mp fun hn => (hd.ratValue_ne_zero_iff _ _).mp hn (hoff i j h)

end Li2Project
