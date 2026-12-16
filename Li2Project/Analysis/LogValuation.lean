module

public import Li2Project.Arithmetic.Valuation
public import Li2Project.Statements

/-! Principal logarithms of rational numbers in terms of their signed prime valuations. -/

public noncomputable section

namespace Li2Project

theorem log_nat_sum {n : ℕ} {S : Finset Nat.Primes} (h : factorSupport n ⊆ S) :
    Real.log (n : ℝ) = ∑ p ∈ S, (n.factorization p.val : ℝ) * Real.log p.val := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hS : n.primeFactors ⊆ S.image (fun p : Nat.Primes => p.val) := by
    intro p hp
    exact Finset.mem_image.mpr ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩,
      h (mem_factorSupport.mpr hp), rfl⟩
  rw [Finset.sum_subset hS]
  · exact Finset.sum_image Nat.Primes.coe_nat_injective.injOn
  intro p _ hp
  rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
  simp [hp]

theorem log_rat_sum {q : ℚ} (hq : q ≠ 0) {S : Finset Nat.Primes} (hS : primeSupport q ⊆ S) :
    Real.log (q : ℝ) = ∑ p ∈ S, (vp p q : ℝ) * Real.log p.val := by
  have hnum : (q.num : ℝ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.mpr hq
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hn := log_nat_sum ((Finset.union_subset_iff.mp hS).1)
  have hd := log_nat_sum ((Finset.union_subset_iff.mp hS).2)
  rw [Nat.cast_natAbs, Int.cast_abs, Real.log_abs] at hn
  rw [Rat.cast_def, Real.log_div hnum hden, hn, hd, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by
    rw [vp_eq_factorization, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_mul]

theorem log_rat_branch (q : ℚ) :
    Complex.log (q : ℂ) = (Real.log (q : ℝ) : ℂ) +
      if q < 0 then piC * Complex.I else 0 := by
  split
  · rename_i h
    have h' : 0 < -(q : ℝ) := neg_pos.mpr (by exact_mod_cast h)
    have e := Complex.log_ofReal_mul h' (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0))
    simpa [Real.log_neg_eq_log, Complex.log_neg_one, piC] using e
  · rename_i h
    simpa using (Complex.ofReal_log (show (0 : ℝ) ≤ q by exact_mod_cast le_of_not_gt h)).symm

theorem complex_log_rat_sum {q : ℚ} (hq : q ≠ 0)
    {S : Finset Nat.Primes} (hS : primeSupport q ⊆ S) :
    Complex.log (q : ℂ) = (∑ p ∈ S, (vp p q : ℂ) * base (some p)) +
      if q < 0 then piC * Complex.I else 0 := by
  rw [log_rat_branch, log_rat_sum hq hS]
  simp [base]

end Li2Project
