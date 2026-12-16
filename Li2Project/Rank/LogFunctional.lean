module

public import Li2Project.Rank.Correction
public import Li2Project.Arithmetic.Wedge
public import Mathlib.LinearAlgebra.StdBasis
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-! Contraction of a symbol against the logarithms of primes. -/

public noncomputable section

namespace Li2Project.Rank
open OAI.NumberTheory.Transcendence

private def vals (q : ℚ) : Nat.Primes → ℚ := fun p => vp p q

private theorem vals_eq_sum (q : ℚ) :
    vals q = ∑ p ∈ primeSupport q, (vp p q : ℚ) • Pi.single p (1 : ℚ) := by
  funext p
  simp only [vals, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
    mul_one, mul_zero]
  by_cases h : p ∈ primeSupport q
  · simp [h]
  · simp [h, vp_eq_zero_of_notMem h]

private theorem log_functional :
    ∃ M : (Nat.Primes → ℚ) →ₗ[ℚ] ℂ, ∀ q, M (vals q) = logAbs q := by
  obtain ⟨M,hM⟩ := Fields.exists_linearMap (Pi.linearIndependent_single_one Nat.Primes ℚ)
    (fun p => base (some p))
  refine ⟨M, fun q => ?_⟩
  rw [vals_eq_sum, logAbs_sum (Finset.Subset.refl _)]
  simp only [map_sum, map_smul, hM]

private def col (p : Nat.Primes) : SymbolSpace →ₗ[ℚ] (Nat.Primes → ℚ) :=
  LinearMap.pi fun r => LinearMap.proj (r,p)

private theorem col_symbol (p : Nat.Primes) (q : ℚ) :
    col p (liSymbol q) = (vp p (1-q) : ℚ) • vals q - (vp p q : ℚ) • vals (1-q) := by
  funext r
  change liSymbol q (r,p) = _
  simp only [liSymbol, commCoeff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vals]
  push_cast
  ring

theorem prime_functional {p : Nat.Primes} {D : CDer} (h : PrimeAction p D) :
    ∃ L : SymbolSpace →ₗ[ℚ] ℂ, ∀ q, D (normalizedRogers q) = L (liSymbol q) := by
  obtain ⟨M,hM⟩ := log_functional
  refine ⟨((2 * piC^2)⁻¹ : ℂ) • (M.comp (col p)), fun q => ?_⟩
  rw [deriv_normalized h.1.1, h.rogers_eq, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.comp_apply, col_symbol, map_sub, map_smul, map_smul, hM, hM]
  simp only [Rat.smul_def, Rat.cast_intCast]
  ring

end Li2Project.Rank
