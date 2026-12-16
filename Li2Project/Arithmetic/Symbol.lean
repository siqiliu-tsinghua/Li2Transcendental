module

public import Li2Project.Arithmetic.OddPrime
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
For a rational argument, the symbol is the alternating product of
the signed prime valuations of q and 1-q. In particular its entries are
rational, even when used to test independence of complex periods.
-/

@[expose] public noncomputable section

namespace Li2Project

abbrev PrimePair := Nat.Primes × Nat.Primes

def liSymbol (q : ℚ) (p : PrimePair) : ℚ :=
  commCoeff p.1 p.2 q

theorem liSymbol_support (q : ℚ) : (Function.support (liSymbol q)).Finite := by
  let S := primeSupport q ∪ primeSupport (1 - q)
  apply ((S ×ˢ S).finite_toSet).subset
  rintro ⟨p, r⟩ h
  simp only [Finset.mem_coe, Finset.mem_product, S, Finset.mem_union]
  constructor <;> by_contra! he <;>
    simp [Function.mem_support, liSymbol, commCoeff, vp_eq_zero_of_notMem he.1,
      vp_eq_zero_of_notMem he.2] at h

@[simp] theorem liSymbol_zero : liSymbol 0 = 0 := by
  ext p
  simp [liSymbol, commCoeff, vp_eq_factorization]

@[simp] theorem liSymbol_one : liSymbol 1 = 0 := by
  ext p
  simp [liSymbol, commCoeff, vp_eq_factorization]

variable {ι : Type*} {q : ι → ℚ}

theorem liSymbol_regular (h : LinearIndependent ℚ (liSymbol ∘ q)) (i : ι) :
    q i ≠ 0 ∧ q i ≠ 1 := by
  have hn : liSymbol (q i) ≠ 0 := h.ne_zero i
  constructor <;> intro he <;> simp [he] at hn

/-- Extend rational coordinates to any characteristic-zero field,
including for matrices with infinitely many rows or columns. -/
theorem independent_rat_coordinates {K : Type*} [Field K] [CharZero K]
    {J : Type*} {v : ι → J → ℚ}
    (h : LinearIndependent ℚ v) :
    LinearIndependent K (fun i j => (v i j : K)) := by
  refine linearIndependent_iff'.mpr fun s c hc i hi => ?_
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro φ
  refine linearIndependent_iff'.mp h s (fun k => φ (c k)) ?_ i hi
  funext j
  have e := congrArg (fun f => φ (f j)) hc
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    map_sum, map_zero] at e ⊢
  convert e using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (c k), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

def symbolMatrix (q : ι → ℚ) (rows : ι → PrimePair) : Matrix ι ι ℚ :=
  Matrix.of fun i j => liSymbol (q i) (rows j)

theorem liSymbol_independent_of_det [Fintype ι] [DecidableEq ι] (rows : ι → PrimePair)
    (h : (symbolMatrix q rows).det ≠ 0) : LinearIndependent ℚ (liSymbol ∘ q) :=
  LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ rows)
    (Matrix.linearIndependent_rows_of_det_ne_zero h)

/-- Rank of the rational symbols in a finite list of arguments. -/
def symbolRank (q : ι → ℚ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range (liSymbol ∘ q)))

theorem exists_liSymbol_basis [Finite ι] (q : ι → ℚ) :
    ∃ f : Fin (symbolRank q) ↪ ι, LinearIndependent ℚ (liSymbol ∘ q ∘ f) ∧
      Submodule.span ℚ (Set.range (liSymbol ∘ q ∘ f)) =
        Submodule.span ℚ (Set.range (liSymbol ∘ q)) := by
  obtain ⟨κ, a, ha, hspan, hi⟩ := exists_linearIndependent' ℚ (liSymbol ∘ q)
  let := Fintype.ofFinite ι
  let := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = symbolRank q := by
    rw [symbolRank, ← hspan, finrank_span_eq_card hi]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨e.toEmbedding.trans ⟨a, ha⟩, hi.comp e e.injective, ?_⟩
  change Submodule.span ℚ (Set.range (((liSymbol ∘ q) ∘ a) ∘ e)) = _
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, hspan]

end Li2Project
