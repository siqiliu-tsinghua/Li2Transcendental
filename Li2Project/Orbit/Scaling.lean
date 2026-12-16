module

public import Li2Project.Conditional.Boundary
public import Li2Project.Orbit.Weight
public import Li2Project.Orbit.Blocks
public import OAI.NumberTheory.Transcendence.Shared.PrimeLogs

/-! Right multiplication by all weight matrices in §4.1 simultaneously.
The column index is the weight. The entries in this file are the numerical
period blocks, after extracting the regularized path coefficients. -/

@[expose] public noncomputable section

namespace Li2Project.Scaling
open OAI.NumberTheory.Transcendence UT3 Matrix

abbrev Point := {z : ℂ // z ∈ qbar ∧ z ≠ 0 ∧ z ≠ 1}

inductive Coord
  | tate
  | kummer (p : Nat.Primes) (i j : Fin 2)
  | dilog (z : Point) (i j : Fin 3)
  | upperValue (z : qbar)

def degree : Coord → ℕ
  | .tate => 1
  | .kummer _ _ j => j.val
  | .dilog _ _ j => j.val
  | .upperValue _ => 2

def P (z : Point) := period tatePeriod (Complex.log z.val) (logB z.val) (li2 z.val)

def K (p : Nat.Primes) := logPeriod tatePeriod (base (some p))

def value : Coord → ℂ
  | .tate => tatePeriod
  | .kummer p i j => K p i j
  | .dilog z i j => P z i j
  | .upperValue z => upper z

def scaled (t : ℂ) : Coord → ℂ
  | .tate => tatePeriod * t
  | .kummer p i j => (K p * !![1,0; 0,t]) i j
  | .dilog z i j => (P z * weight t) i j
  | .upperValue z => upper z * t^2

theorem scaled_eq (t : ℂ) : scaled t = fun i => value i * t ^ degree i := by
  funext i
  cases i with
  | tate | upperValue => simp [value,degree,scaled]
  | kummer p i j =>
    have hk : !![1,0; 0,t] = diagonal (fun j : Fin 2 => t ^ j.val) := by
      rw [diagonal_fin_two]
      simp
    simp only [scaled, value, degree, hk, Matrix.mul_diagonal]
  | dilog z i j =>
    have hw : weight t = diagonal (fun j : Fin 3 => t ^ j.val) := by
      rw [diagonal_fin_three]
      simp [weight, upper3]
    simp only [scaled, value, degree, hw, Matrix.mul_diagonal]

variable {D : CDer}

theorem weighted (h : WeightAction D) (i : Coord) :
    D (value i) = -2 * (degree i : ℂ) * value i := by
  have hτ : D tatePeriod = -2 * tatePeriod := h.2.1 _ (by simp)
  cases i with
  | tate => simp [degree,value,hτ]
  | upperValue z => norm_num [degree,value,(h.2.2 _ z.property).2]
  | kummer p i j =>
    have hl : D (base (some p)) = -2 * base (some p) :=
      h.2.1 _ (primeLog_mem_logSpace p)
    fin_cases i <;> fin_cases j <;> simp [value,degree,K,logPeriod,hτ,hl]
  | dilog z i j =>
    have ha : D (Complex.log z.val) = -2 * Complex.log z.val :=
      h.2.1 _ (by rw [Complex.exp_log z.property.2.1]; exact z.property.1)
    have hb : D (logB z.val) = -2 * logB z.val := by
      have h1 : 1 - z.val ≠ 0 := sub_ne_zero.mpr z.property.2.2.symm
      have hq : Complex.exp (Complex.log (1-z.val)) ∈ qbar := by
        rw [Complex.exp_log h1]
        exact qbar.sub_mem qbar.one_mem z.property.1
      rw [logB,map_neg,h.2.1 _ hq]
      ring
    have hl := (h.2.2 _ z.property.1).1
    fin_cases i <;> fin_cases j <;>
      simp [value,degree,P,period,hl,hb,z.property.2.1,pow_two,D.leibniz,smul_eq_mul,ha,hτ] <;> ring

theorem preserves (h : WeightAction D) (t : ℂ) : Preserves value (scaled t) := by
  rw [scaled_eq]
  exact preserves_scaling D value degree (weighted h) t

end Li2Project.Scaling
