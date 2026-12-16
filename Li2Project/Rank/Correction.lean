module

public import Li2Project.Conditional.Rational

/-! The logarithmic correction for the two boundary values.
Real.log is the real logarithm of the absolute value off zero, extended
by zero at zero. This keeps the formulas valid at both endpoints. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence

def logAbs (q : ℚ) : ℂ := Real.log (q : ℝ)

def lipTerm (b : Bool) (q : ℚ) : ℂ :=
  if 1 < q then (if b then -(piC * Complex.I) else piC * Complex.I) else 0

def logCorrection (b : Bool) (q : ℚ) : ℂ :=
  logAbs q * (logAbs (1-q) / 2 + lipTerm b q)

def rogers (q : ℚ) : ℂ := li2 (q : ℂ) + logCorrection false q

def normalizedRogers (q : ℚ) : ℂ := rogers q / piC ^ 2

@[simp] theorem logAbs_zero : logAbs 0 = 0 := by simp [logAbs]
@[simp] theorem logAbs_one : logAbs 1 = 0 := by simp [logAbs]

theorem logAbs_sum {q : ℚ} {S : Finset Nat.Primes} (h : primeSupport q ⊆ S) :
    logAbs q = ∑ p ∈ S, (vp p q : ℚ) • base (some p) := by
  by_cases hq : q = 0
  · simp [hq, vp]
  rw [logAbs, log_rat_sum hq h]
  simp [base, Rat.smul_def]

theorem logB_eq_logAbs (q : ℚ) :
    logB q = -(logAbs (1-q) + lipTerm false q) := by
  rw [logB, ← Rat.cast_one (α := ℂ), ← Rat.cast_sub, log_rat_branch]
  simp [lipTerm, logAbs]

theorem ratValue_add_correction (b : Bool) (q : ℚ) :
    ratValue b q + logCorrection b q = rogers q := by
  cases b
  · rfl
  change upper q + _ = li2 q + _
  rcases lt_trichotomy q 1 with h|h|h
  · rw [upper_off_cut (z := (q : ℂ)) (by intro _; simp; exact_mod_cast h)]
    simp [logCorrection, lipTerm, h.not_gt]
  · simp [h, upper, piC, logCorrection]
  · have e := jump_on_cut (show 1 < (q : ℝ) by exact_mod_cast h)
    rw [show ((q : ℝ) : ℂ) = (q : ℂ) by simp] at e
    rw [sub_eq_iff_eq_add.mp e]
    simp only [logCorrection, logAbs, lipTerm, h, ↓reduceIte, Bool.false_eq_true]
    ring

theorem ratValue_eq_normalized (b : Bool) (q : ℚ) :
    ratValue b q = piC ^ 2 * normalizedRogers q - logCorrection b q := by
  rw [normalizedRogers, mul_div_cancel₀ _ (pow_ne_zero _ piC_ne_zero),
    ← ratValue_add_correction b, add_sub_cancel_right]

variable {D : CDer} {p : Nat.Primes}

theorem PrimeDirection.logAbs_eq (hd : PrimeDirection p D) (q : ℚ) :
    D (logAbs q) = vp p q := by
  by_cases hq : q = 0
  · simp [hq,vp]
  have e := hd.log_rat hq
  rw [log_rat_branch, map_add] at e
  have h : D (if q < 0 then piC * Complex.I else 0) = 0 := by
    split <;> simp [D.leibniz, hd.1, deriv_I]
  rw [h, add_zero] at e
  exact e

theorem PrimeAction.rogers_eq (hd : PrimeAction p D) (q : ℚ) :
    D (rogers q) = (vp p (1-q) * logAbs q - vp p q * logAbs (1-q)) / 2 := by
  by_cases hq : q = 0
  · simp [hq,rogers,logCorrection]
  by_cases h1 : q = 1
  · have h6 : D 6 = 0 := by simpa using D.map_natCast 6
    simp [h1,rogers,logCorrection,D.leibniz,D.leibniz_div,pow_two,hd.1.1,h6]
  have e : D (lipTerm false q) = 0 := by
    unfold lipTerm
    split <;> simp [D.leibniz,hd.1.1,deriv_I]
  rw [rogers,map_add,hd.2 q hq h1,logB_eq_logAbs,logCorrection]
  simp only [D.leibniz, D.leibniz_div, smul_eq_mul, deriv_two, hd.1.logAbs_eq, map_add, e]
  ring

theorem WeightAction.logAbs_eq (h : WeightAction D) (q : ℚ) :
    D (logAbs q) = -2 * logAbs q := by
  rw [logAbs_sum (Finset.Subset.refl _), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Derivation.map_smul, h.2.1 (base (some p)) (primeLog_mem_logSpace p),
    Rat.smul_def, Rat.smul_def, mul_left_comm]

theorem WeightAction.rogers_eq (h : WeightAction D) (q : ℚ) :
    D (rogers q) = -4 * rogers q := by
  have e : D (lipTerm false q) = -2 * lipTerm false q := by
    unfold lipTerm
    split <;> simp [D.leibniz,h.1,deriv_I]
    ring
  have hl := (h.2.2 q (qbar.algebraMap_mem q)).1
  simp only [rogers, logCorrection, map_add, hl, D.leibniz, D.leibniz_div, smul_eq_mul,
    deriv_two, h.logAbs_eq, e]
  ring

theorem WeightAction.normalized_fixed (h : WeightAction D) (q : ℚ) :
    D (normalizedRogers q) = 0 := by
  simp only [normalizedRogers, D.leibniz_div, pow_two, D.leibniz, smul_eq_mul,
    h.rogers_eq, h.1]
  ring

theorem deriv_normalized {D : CDer} (h : D piC = 0) (q : ℚ) :
    D (normalizedRogers q) = D (rogers q) / piC ^ 2 := by
  have e : D (piC ^ 2) = 0 := D.constField.pow_mem h 2
  rw [normalizedRogers, D.leibniz_div, e]
  simp only [smul_eq_mul, mul_zero, sub_zero]
  have hπ := piC_ne_zero
  field_simp

end Li2Project
