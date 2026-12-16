module

import Li2Project.Orbit.Blocks
import Li2Project.Orbit.Flow

open Li2Project Li2Project.UT3

private def p3 : Nat.Primes := ⟨3,by decide⟩

example (τ A B L : ℂ) :
    let U := primeShift twoPrime (1/3) 1
    let V := primeShift p3 (1/3) 1
    period τ A B L * matrix (U * V * U⁻¹ * V⁻¹) = period τ A B (L+1) := by
  dsimp only
  rw [prime_commutator, show commCoeff twoPrime p3 (1/3) = 1 by decide +kernel, period_mul]
  simp

example (τ A B L w : ℂ) (n : ℕ) :
    period τ A B L * matrix (isolate (velocityWord ⟨1,-1,w⟩)) ^ n =
      period τ (A-n) (B+n) (L-n*B-(n:ℂ)^2/2) := by
  rw [show (⟨1,-1,w⟩ : UT3 ℂ) = ⟨-(-1),-1,w⟩ by rw [neg_neg], isolate_eq, period_powers]
  congr 1 <;> ring

#check @preserves_flow
#check @period_powers
#check @odd_diagonal
#print axioms Li2Project.UT3.matrix_mul
#print axioms Li2Project.UT3.weight_conjugate
#print axioms Li2Project.UT3.isolate_eq
#print axioms Li2Project.UT3.period_powers
#print axioms Li2Project.UT3.logarithm_powers
#print axioms Li2Project.UT3.prime_commutator
#print axioms Li2Project.UT3.odd_diagonal
#print axioms Li2Project.preserves_flow
