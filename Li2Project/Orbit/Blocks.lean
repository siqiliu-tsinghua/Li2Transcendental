module

public import Li2Project.Orbit.UT3
public import Li2Project.Arithmetic.OddPrime

/-! The finite block computations in (1) and (3), including the τ factor. -/

@[expose] public noncomputable section

namespace Li2Project.UT3
open Matrix

def period (τ A B L : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  upper3 τ (τ^2) B (τ*A) L

def logPeriod (τ l : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1,l; 0,τ]

theorem period_mul (τ A B L : ℂ) (U : UT3 ℂ) :
    period τ A B L * matrix U = period τ (A+U.y) (B+U.x) (L+U.y*B+U.w) := by
  simp only [period, matrix, upper3_mul, mul_one, mul_add]
  congr 1 <;> ac_rfl

theorem logPeriod_mul (τ l : ℂ) (U : UT3 ℂ) :
    logPeriod τ l * kummer U = logPeriod τ (l+U.x) := by
  simp only [logPeriod, kummer, Matrix.mul_fin_two, mul_one, one_mul, mul_zero, zero_mul,
    zero_add, add_zero, add_comm U.x l]

theorem period_shift (τ A B L a b t : ℂ) :
    period τ A B L * matrix (shift a b t) =
      period τ (A+t*a) (B-t*b) (L+t*a*B-t^2*a*b/2) := by
  rw [period_mul]
  simp [shift,sub_eq_add_neg,neg_div]

theorem period_powers (τ A B L a b : ℂ) (n : ℕ) :
    period τ A B L * matrix (shift a b 1) ^ n =
      period τ (A+n*a) (B-n*b) (L+n*a*B-(n:ℂ)^2*a*b/2) := by
  rw [← matrix_pow,shift_pow,period_shift]

theorem logarithm_powers (τ l c : ℂ) (n : ℕ) :
    logPeriod τ l * kummer (isolate (velocityWord ⟨c,0,0⟩)) ^ n =
      logPeriod τ (l+n*c) := by
  rw [show (⟨c,0,0⟩ : UT3 ℂ) = ⟨-(-c),0,0⟩ by rw [neg_neg], isolate_eq]
  change _ * (toKummer _) ^ n = _
  rw [← map_pow, shift_pow]
  change _ * kummer _ = _
  simp [logPeriod_mul, shift]

theorem period_commutator (τ A B L a b c d s t : ℂ) :
    period τ A B L *
      matrix (shift a b s * shift c d t * (shift a b s)⁻¹ * (shift c d t)⁻¹) =
    period τ A B (L+s*t*(a*d-c*b)) := by
  rw [shift_commutator,period_mul]
  simp

def primeShift (p : Nat.Primes) (q : ℚ) (t : ℂ) : UT3 ℂ :=
  shift (vp p q) (vp p (1-q)) t

theorem prime_commutator (r p : Nat.Primes) (q : ℚ) :
    primeShift r q 1 * primeShift p q 1 * (primeShift r q 1)⁻¹ * (primeShift p q 1)⁻¹ =
      ⟨0,0,(commCoeff r p q : ℂ)⟩ := by
  simp [primeShift,shift_commutator,commCoeff]

theorem odd_diagonal (τ A B L : ℂ) (p s : OddPrime) :
    let U := primeShift twoPrime (reciprocal s) 1
    let V := primeShift p.val (reciprocal s) 1
    period τ A B L * matrix (U * V * U⁻¹ * V⁻¹) =
      period τ A B (L + if p = s then (diagValue s : ℂ) else 0) := by
  dsimp only
  rw [prime_commutator,commCoeff_reciprocal,period_mul]
  split <;> simp

end Li2Project.UT3
