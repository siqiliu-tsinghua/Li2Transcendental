module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Signed rational valuations, finite support and the rational units ±1. -/

@[expose] public noncomputable section

namespace Li2Project

local instance primeValFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

def vp (p : Nat.Primes) (q : ℚ) : ℤ := padicValRat p.val q

theorem vp_mul (p : Nat.Primes) {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    vp p (x * y) = vp p x + vp p y :=
  padicValRat.mul hx hy

@[simp] theorem vp_inv (p : Nat.Primes) (x : ℚ) : vp p x⁻¹ = -vp p x :=
  padicValRat.inv x

@[simp] theorem vp_neg (p : Nat.Primes) (x : ℚ) : vp p (-x) = vp p x :=
  padicValRat.neg x

@[simp] theorem vp_prime (p s : Nat.Primes) :
    vp p (s.val : ℚ) = if p = s then 1 else 0 := by
  unfold vp
  split
  · subst s
    exact padicValRat.self p.property.one_lt
  · rename_i h
    rw [padicValRat.of_nat, padicValNat_primes (mt Subtype.ext h), Int.ofNat_zero]

def factorSupport (n : ℕ) : Finset Nat.Primes := n.primeFactors.subtype Nat.Prime

@[simp] theorem mem_factorSupport {p : Nat.Primes} {n : ℕ} :
    p ∈ factorSupport n ↔ p.val ∈ n.primeFactors := Finset.mem_subtype

def primeSupport (q : ℚ) : Finset Nat.Primes :=
  factorSupport q.num.natAbs ∪ factorSupport q.den

theorem vp_eq_factorization (p : Nat.Primes) (q : ℚ) :
    vp p q = (q.num.natAbs.factorization p.val : ℤ) - q.den.factorization p.val := by
  rw [Nat.factorization_def _ p.property, Nat.factorization_def _ p.property]
  rfl

theorem vp_eq_zero_of_notMem {q : ℚ} {p : Nat.Primes} (h : p ∉ primeSupport q) :
    vp p q = 0 := by
  simp only [primeSupport, Finset.mem_union, mem_factorSupport,
    ← Nat.support_factorization, Finsupp.mem_support_iff, not_or, not_ne_iff] at h
  rw [vp_eq_factorization, h.1, h.2, sub_self]

theorem finite_support_vp (q : ℚ) : (Function.support fun p => vp p q).Finite :=
  (primeSupport q).finite_toSet.subset fun _ hp => by
    by_contra h
    exact hp (vp_eq_zero_of_notMem h)

/-- If every prime exponent vanishes, numerator and denominator have the
same factorization, so the only possibilities for a nonzero rational are ±1. -/
theorem exists_vp_ne_zero {q : ℚ} (h0 : q ≠ 0) (h1 : q ≠ 1) (hm : q ≠ -1) :
    ∃ p : Nat.Primes, vp p q ≠ 0 := by
  by_contra! hn
  have he : q.num.natAbs = q.den := by
    refine Nat.eq_of_factorization_eq (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr h0))
      q.den_ne_zero fun p => ?_
    by_cases hp : p.Prime
    · have h := (vp_eq_factorization ⟨p, hp⟩ q).symm.trans (hn _)
      exact Int.ofNat_inj.mp (sub_eq_zero.mp h)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
        Nat.factorization_eq_zero_of_not_prime _ hp]
  have hd : (q.den : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr q.den_ne_zero
  rcases Int.natAbs_eq_iff.mp he with h | h
  · apply h1
    rw [← q.num_divInt_den, h, Rat.divInt_self' hd]
  · apply hm
    rw [← q.num_divInt_den, h, ← Rat.neg_divInt, Rat.divInt_self' hd]

end Li2Project
