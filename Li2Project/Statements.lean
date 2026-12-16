module

public import Li2Project.Analysis.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Li2Project.Arithmetic.Primes

/-! The four targets use actual complex values and indexed families. -/

@[expose] public noncomputable section

namespace Li2Project

local notation "ℚ̄" => algebraicClosure ℚ ℂ

def catalan : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ 2

def piPair (w : ℂ) : Option Unit → ℂ :=
  fun i => i.elim piC (fun _ => w)

def base : Option Nat.Primes → ℂ :=
  fun i => i.elim piC (fun p => ↑(Real.log (p.val : ℝ)))

def family : Option Nat.Primes ⊕ OddPrime → ℂ :=
  Sum.elim base (fun p => li2 ((p.val.val : ℂ)⁻¹))

/-- Transcendence at nonzero algebraic arguments. -/
def T1 : Prop := ∀ z : ℂ, IsAlgebraic ℚ z → z ≠ 0 →
  Transcendental ℚ (li2 z) ∧ Transcendental ℚ (upper z)

/-- Exact classification of transcendence, separately for both boundary values. -/
def T1Iff : Prop := ∀ z : ℂ, IsAlgebraic ℚ z →
  (Transcendental ℚ (li2 z) ↔ z ≠ 0) ∧ (Transcendental ℚ (upper z) ↔ z ≠ 0)

/-- The rational implication admits a proof by prime derivations alone. -/
def T2 : Prop := ∀ q : ℚ, q ≠ 0 → q ≠ 1 → q ≠ -1 →
  AlgebraicIndependent ℚ̄ (piPair (li2 (q : ℂ))) ∧
  AlgebraicIndependent ℚ̄ (piPair (upper (q : ℂ)))

/-- Exact classification of independence from π at every algebraic argument. -/
def T2Iff : Prop := ∀ z : ℂ, IsAlgebraic ℚ z →
  (AlgebraicIndependent ℚ̄ (piPair (li2 z)) ↔ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1) ∧
  (AlgebraicIndependent ℚ̄ (piPair (upper z)) ↔ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1)

def T3 : Prop := AlgebraicIndependent ℚ̄ family

def T4 : Prop := AlgebraicIndependent ℚ̄ (piPair (catalan : ℂ))

end Li2Project
