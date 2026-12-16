module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
A completely additive function on the positive integers below a prime
which is unchanged under reflection about the half-prime is zero there.

For a multiplier n, first multiply an arbitrary residue x by a smaller d
so that d*x has a signed representative r with n*r < p. Then multiplication
by n can be evaluated in the integers. Iterating around a finite orbit
shows that the additive increment has to vanish.
-/

public section

namespace Li2Project.Residue

variable {p : ℕ} [Fact p.Prime]

private theorem cast_ne_zero {n : ℕ} (hn : 0 < n) (hp : n < p) :
    (n : ZMod p) ≠ 0 :=
  (ZMod.val_ne_zero _).mp (by rw [ZMod.val_natCast_of_lt hp]; exact hn.ne')

/-- A short signed representative obtained by Dirichlet approximation. -/
theorem short_mul {n : ℕ} (hn : 1 < n) (hp : n < p) {x : ZMod p} (hx : x ≠ 0) :
    ∃ d r : ℕ, 0 < d ∧ d < n ∧ 0 < r ∧ n * r < p ∧
      ((d : ZMod p) * x = r ∨ (d : ZMod p) * x = -r) := by
  have pp : Nat.Prime p := Fact.out
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast pp.pos
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  obtain ⟨d, hd, hdn, h⟩ := Real.exists_nat_abs_mul_sub_round_le
    (x.val / (p : ℝ)) (show 0 < n - 1 by omega)
  let j := round ((d : ℝ) * (x.val / (p : ℝ)))
  let z : ℤ := d * (x.val : ℤ) - j * p
  have he : (z : ℝ) = (d * (x.val / (p : ℝ)) - j) * p := by
    simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp
  have hb : n * z.natAbs ≤ p := by
    rw [Nat.cast_sub hn.le, Nat.cast_one, sub_add_cancel] at h
    have h' : |d * (x.val / (p : ℝ)) - j| * n ≤ 1 := (le_div_iff₀ hn₀).mp h
    have hm : (n : ℝ) * |(z : ℝ)| ≤ p := by
      rw [he, abs_mul, abs_of_pos hp₀, ← mul_assoc, mul_comm (n : ℝ)]
      exact (mul_le_mul_of_nonneg_right h' hp₀.le).trans (one_mul _).le
    rw [← Nat.cast_le (α := ℤ), Nat.cast_mul, Int.natCast_natAbs]
    exact_mod_cast hm
  have hdx : (z : ZMod p) = d * x := by simp [z]
  have hd' : d < n := by omega
  have hne : z ≠ 0 := by
    intro hz
    exact mul_ne_zero (cast_ne_zero hd (hd'.trans hp)) hx (hdx.symm.trans (by rw [hz]; simp))
  have hlt : n * z.natAbs < p := by
    refine lt_of_le_of_ne hb fun heq => ?_
    have hdv : n ∣ p := ⟨_, heq.symm⟩
    exact ((Nat.dvd_prime pp).mp hdv).elim hn.ne' hp.ne
  refine ⟨d, z.natAbs, hd, hd', Int.natAbs_pos.mpr hne, hlt, ?_⟩
  rw [← hdx]
  rcases Int.natAbs_eq_iff.mp (rfl : z.natAbs = z.natAbs) with heq | heq
  · left
    simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ZMod p) heq
  · right
    simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast : ℤ → ZMod p) heq

private theorem increment_zero {F : ZMod p → ℚ} {a : ZMod p} (ha : a ≠ 0) {c : ℚ}
    (h : ∀ x : ZMod p, x ≠ 0 → F (a*x) = c + F x) : c = 0 := by
  have he (i : ℕ) : F (a^i) = i * c + F 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', h _ (pow_ne_zero i ha), ih, Nat.cast_succ]
      ring
  have e := he (p - 1)
  rw [ZMod.pow_card_sub_one_eq_one ha] at e
  have hn : ((p - 1 : ℕ) : ℚ) ≠ 0 := by
    have hp : Nat.Prime p := Fact.out
    exact_mod_cast Nat.sub_ne_zero_of_lt hp.one_lt
  exact (mul_eq_zero.mp (show ((p-1 : ℕ) : ℚ) * c = 0 by linarith)).resolve_left hn

/-- Restricted additivity and reflection force triviality on the whole interval. -/
theorem vanishing (f : ℕ → ℚ)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → a*b < p → f (a*b) = f a + f b)
    (hs : ∀ a : ℕ, 0 < a → a < p → f a = f (p-a)) :
    ∀ n : ℕ, 0 < n → n < p → f n = 0 := by
  let F : ZMod p → ℚ := fun x => f x.val
  have hneg (x : ZMod p) (hx : x ≠ 0) : F (-x) = F x := by
    let : NeZero x := ⟨hx⟩
    dsimp only [F]
    rw [ZMod.val_neg_of_ne_zero]
    exact (hs _ (Nat.pos_of_ne_zero ((ZMod.val_ne_zero x).mpr hx)) x.val_lt).symm
  have claim (n : ℕ) (hn : 0 < n) (hnp : n < p) :
      f n = 0 ∧ ∀ x : ZMod p, x ≠ 0 → F (n*x) = F x := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases he : n = 1
      · subst n
        have h := hm 1 1 hn hn (by simpa)
        simp only [one_mul] at h
        exact ⟨by linarith, by simp⟩
      have cn := cast_ne_zero hn hnp
      have inc (x : ZMod p) (hx : x ≠ 0) : F (n*x) = f n + F x := by
        obtain ⟨d,r,hd,hdn,hr,hnr,hdr⟩ := short_mul (by omega) hnp hx
        have hfix := (ih d hdn hd (hdn.trans hnp)).2
        have hrp := lt_of_le_of_lt (Nat.le_mul_of_pos_left r hn) hnr
        rw [← hfix _ (mul_ne_zero cn hx), mul_left_comm, ← hfix _ hx]
        have hmul : F (↑(n*r)) = f n + F (↑r) := by
          dsimp only [F]
          rw [ZMod.val_natCast_of_lt hnr, ZMod.val_natCast_of_lt hrp, hm n r hn hr hnr]
        rcases hdr with heq | heq
        · rw [heq, ← Nat.cast_mul, hmul]
        · rw [heq, mul_neg, ← Nat.cast_mul, hneg _ (cast_ne_zero (Nat.mul_pos hn hr) hnr),
            hneg _ (cast_ne_zero hr hrp), hmul]
      have hz := increment_zero cn inc
      exact ⟨hz, fun x hx => (inc x hx).trans (by rw [hz, zero_add])⟩
  exact fun n hn hnp => (claim n hn hnp).1

end Li2Project.Residue
