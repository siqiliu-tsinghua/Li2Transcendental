module

public import Li2Project.Orbit.Relations
public import OAI.NumberTheory.Transcendence.Shared.CDer
public import Mathlib.Algebra.Polynomial.Derivative

/-!
Finite Taylor expansions of a field derivation. If the third iterate
vanishes on each chosen coordinate, every algebraic relation vanishes
along the resulting quadratic curve. The index set may be infinite.
-/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence Polynomial

namespace Flow
variable {D : CDer} {p q : ℂ[X]}

/-- Successive derivatives at zero recover the given field derivation. -/
def Compatible (D : CDer) (p : ℂ[X]) : Prop :=
  ∀ n : ℕ, eval 0 (derivative^[n+1] p) = D (eval 0 (derivative^[n] p))

theorem Compatible.deriv (hp : Compatible D p) : Compatible D (derivative p) := by
  intro n
  rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
  exact hp (n+1)

theorem deriv_add (p q : ℂ[X]) (n : ℕ) :
    derivative^[n] (p+q) = derivative^[n] p + derivative^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]

theorem Compatible.add (hp : Compatible D p) (hq : Compatible D q) :
    Compatible D (p+q) := by
  intro n
  rw [deriv_add,deriv_add,eval_add,eval_add,map_add,hp,hq]

theorem Compatible.mul (hp : Compatible D p) (hq : Compatible D q) :
    Compatible D (p*q) := by
  intro n
  induction n generalizing p q with
  | zero =>
    have a : eval 0 (derivative p) = D (eval 0 p) := hp 0
    have b : eval 0 (derivative q) = D (eval 0 q) := hq 0
    change eval 0 (derivative (p*q)) = D (eval 0 (p*q))
    rw [derivative_mul, eval_add, eval_mul, eval_mul, eval_mul, a, b, D.leibniz,
      smul_eq_mul,smul_eq_mul]
    ring
  | succ n ih =>
    rw [Function.iterate_succ_apply _ (n+1), Function.iterate_succ_apply _ n (p*q),
      derivative_mul, deriv_add, deriv_add, eval_add, eval_add, map_add,
      ih hp.deriv hq, ih hp hq.deriv]

theorem compatible_const {z : ℂ} (h : D z = 0) : Compatible D (C z) := by
  intro n
  cases n <;> simp [Function.iterate_succ_apply, h]

theorem Compatible.eq_zero (hp : Compatible D p) (h : eval 0 p = 0) : p = 0 := by
  have ht (n : ℕ) : eval 0 (derivative^[n] p) = 0 := by
    induction n with
    | zero => exact h
    | succ n ih => rw [hp,ih,map_zero]
  ext n
  have he := ht n
  rw [← coeff_zero_eq_eval_zero,coeff_iterate_derivative,zero_add,Nat.descFactorial_self,
    nsmul_eq_mul] at he
  rw [coeff_zero]
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

def jet (D : CDer) (z : ℂ) : ℂ[X] :=
  C z + C (D z) * X + C (D (D z) / 2) * X^2

@[simp] theorem eval_jet (D : CDer) (z t : ℂ) :
    eval t (jet D z) = z + D z * t + D (D z) / 2 * t^2 := by simp [jet]

theorem jet_deriv (D : CDer) (z : ℂ) :
    derivative (jet D z) = C (D z) + C (D (D z)) * X := by
  simp only [jet, map_add, derivative_C, derivative_C_mul, derivative_X, derivative_X_pow,
    mul_one, zero_add, Nat.cast_ofNat, Nat.reduceSub, pow_one, ← mul_assoc, ← map_mul]
  rw [div_mul_cancel₀ _ (by norm_num)]

theorem compatible_jet {z : ℂ} (h : D (D (D z)) = 0) : Compatible D (jet D z) := by
  intro n
  rcases n with _|_|n
  · simp [jet_deriv]
  · simp [Function.iterate_succ_apply, jet_deriv]
  · have e := compatible_const h n
    simpa only [Function.iterate_succ_apply _ (n+2) (jet D z),
      Function.iterate_succ_apply _ (n+1) (jet D z), jet_deriv, map_add, derivative_C,
      derivative_C_mul, derivative_X, mul_one, zero_add, Function.iterate_succ_apply]
      using e

end Flow

theorem preserves_flow {ι : Type} (D : CDer) (x : ι → ℂ)
    (hx : ∀ i, D (D (D (x i))) = 0) (t : ℂ) :
    Preserves x (fun i => x i + D (x i) * t + D (D (x i)) / 2 * t^2) := by
  intro f hf
  have h (g : MvPolynomial ι qbar) :
      ∃ p : ℂ[X], Flow.Compatible D p ∧ ∀ u : ℂ, eval u p =
        MvPolynomial.aeval (fun i => x i + D (x i) * u + D (D (x i)) / 2 * u^2) g := by
    induction g using MvPolynomial.induction_on with
    | C z =>
      exact ⟨C (z : ℂ), Flow.compatible_const (D.eq_zero_qbar z.property), by
        intro u; rw [eval_C,MvPolynomial.aeval_C]; rfl⟩
    | add a b ha hb =>
      obtain ⟨p,hp,e⟩ := ha
      obtain ⟨q,hq,d⟩ := hb
      exact ⟨p+q,hp.add hq,fun u => by rw [eval_add,e,d,map_add]⟩
    | mul_X a i ha =>
      obtain ⟨p,hp,e⟩ := ha
      exact ⟨p * Flow.jet D (x i), hp.mul (Flow.compatible_jet (hx i)),
        fun u => by rw [eval_mul,e,Flow.eval_jet,map_mul,MvPolynomial.aeval_X]⟩
  obtain ⟨p,hp,he⟩ := h f
  have h0 : eval 0 p = 0 := by simpa [hf] using he 0
  rw [← he,hp.eq_zero h0,eval_zero]

end Li2Project
