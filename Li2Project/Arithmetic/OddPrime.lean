module

public import Li2Project.Arithmetic.Primes
public import Li2Project.Arithmetic.Valuation

/-! The commutator on reciprocal odd primes is diagonal, including its sign. -/

@[expose] public noncomputable section

namespace Li2Project

def twoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩

def reciprocal (s : OddPrime) : ℚ := (s.val.val : ℚ)⁻¹

def commCoeff (r p : Nat.Primes) (q : ℚ) : ℤ :=
  vp r q * vp p (1 - q) - vp p q * vp r (1 - q)

theorem oddPrime_gt_two (s : OddPrime) : 2 < s.val.val :=
  lt_of_le_of_ne s.val.property.two_le s.property.symm

theorem oddPrime_sub_one_dvd (s : OddPrime) : 2 ∣ s.val.val - 1 := by
  obtain ⟨k, hk⟩ := s.val.property.odd_of_ne_two s.property
  exact ⟨k, by omega⟩

def diagValue (s : OddPrime) : ℕ := padicValNat 2 (s.val.val - 1)

theorem diagValue_pos (s : OddPrime) : 0 < diagValue s :=
  one_le_padicValNat_of_dvd (Nat.sub_ne_zero_of_lt s.val.property.one_lt)
    (oddPrime_sub_one_dvd s)

theorem reciprocal_pos (s : OddPrime) : 0 < reciprocal s :=
  inv_pos.mpr (by exact_mod_cast s.val.property.pos)

theorem reciprocal_lt_one (s : OddPrime) : reciprocal s < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast s.val.property.one_lt)

@[simp] theorem vp_two_reciprocal (s : OddPrime) : vp twoPrime (reciprocal s) = 0 := by
  have hn : twoPrime ≠ s.val := fun h => s.property (congrArg Subtype.val h.symm)
  simp [reciprocal, hn]

theorem vp_reciprocal (p s : OddPrime) :
    vp p.val (reciprocal s) = if p = s then -1 else 0 := by
  by_cases h : p = s
  · subst p
    simp [reciprocal]
  · simp [reciprocal, h, mt Subtype.ext h]

theorem vp_two_complement (s : OddPrime) : vp twoPrime (1 - reciprocal s) = diagValue s := by
  have hs : (s.val.val : ℚ) ≠ 0 := by exact_mod_cast s.val.property.ne_zero
  have hn : (s.val.val - 1 : ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt s.val.property.one_lt
  have he : 1 - reciprocal s = ((s.val.val - 1 : ℕ) : ℚ) * reciprocal s := by
    rw [Nat.cast_sub s.val.property.one_lt.le, Nat.cast_one, sub_mul, one_mul]
    unfold reciprocal
    rw [mul_inv_cancel₀ hs]
  rw [he, vp_mul _ (by exact_mod_cast hn) (reciprocal_pos s).ne',
    vp_two_reciprocal, add_zero]
  exact padicValRat.of_nat

theorem commCoeff_reciprocal (p s : OddPrime) :
    commCoeff twoPrime p.val (reciprocal s) = if p = s then (diagValue s : ℤ) else 0 := by
  rw [commCoeff, vp_two_reciprocal, vp_reciprocal, vp_two_complement]
  split <;> simp

theorem commCoeff_diag_ne (p : OddPrime) :
    commCoeff twoPrime p.val (reciprocal p) ≠ 0 := by
  rw [commCoeff_reciprocal, ite_eq_left rfl]
  exact_mod_cast (diagValue_pos p).ne'

end Li2Project
