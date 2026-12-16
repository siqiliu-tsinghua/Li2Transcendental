module

public import Li2Project.Rank.Recover

/-! In the table restricted to prime denominators, use fifths in
place of quarters. Four reflection equations suffice to recover π
up to algebraicity. -/

public noncomputable section

namespace Li2Project.Height
open OAI.NumberTheory.Transcendence MvPolynomial

private def det {R : Type*} [CommRing R] (x y z : R) : R :=
  (2*y-x) * (x^2 - 2*x*y + z^2) - (2*x+y) * (z-x)^2

private theorem det_ne (hb : AlgebraicIndependent qbar base) :
    det (natLog 2) (natLog 3) (natLog 5) ≠ 0 := by
  let i := some twoPrime
  let j : Option Nat.Primes := some ⟨3,by decide⟩
  let k : Option Nat.Primes := some ⟨5,by decide⟩
  let P : MvPolynomial (Option Nat.Primes) qbar := det (X i) (X j) (X k)
  have eval_det (v : Option Nat.Primes → ℂ) :
      aeval v P = det (v i) (v j) (v k) := by
    simp only [P, det, map_sub, map_add, map_mul, map_pow, map_ofNat, aeval_X]
  intro h
  change det (base i) (base j) (base k) = 0 at h
  have hp : P = 0 := hb (by rw [eval_det, map_zero, h])
  let f : Option Nat.Primes → ℂ := fun p => if p = i then 1 else 0
  have e := eval_det f
  rw [hp, map_zero, show f i = 1 from ite_eq_left rfl,
    show f j = 0 from ite_eq_right (by decide), show f k = 0 from ite_eq_right (by decide)] at e
  norm_num [det] at e

private theorem eliminate {x y z u v w t : ℂ} (hne : det x y z ≠ 0)
    (e1 : t = 2*x*u)
    (e2 : t = (2*y-x)*v - y*u)
    (e3 : t = (2*z-2*x)*w - 2*z*u)
    (e4 : t = (2*z-x-y)*w - (z-y)*u - (z-x)*v) : t = 0 := by
  have h1 : (2*y-x)*v = (2*x+y)*u := by linear_combination e1 - e2
  have h2 : (z-x)*w = (x+z)*u := by linear_combination (e1 - e3) / 2
  have h3 : (x-y)*w + (y+z)*u = (z-x)*v := by linear_combination e3 - e4
  -- Eliminate w, then v, without dividing by any of the coefficients.
  have h4 : (x^2 - 2*x*y + z^2)*u = (z-x)^2*v := by
    rw [show x^2 - 2*x*y + z^2 = (x-y)*(x+z) + (y+z)*(z-x) by ring,
      add_mul, mul_assoc (x-y), ← h2, pow_two, mul_assoc (z-x) (z-x), ← h3, mul_add]
    congr 1 <;> ac_rfl
  have e : det x y z * u = 0 := by
    rw [det, sub_mul, mul_assoc (2*y-x), h4, mul_right_comm (2*x+y) _ u, ← h1, sub_eq_zero]
    ac_rfl
  rw [e1, (mul_eq_zero.mp e).resolve_left hne, mul_zero]

theorem Covers.fixes_pi {N : ℕ} {s : Set ℂ} {D : CDer} (hs : Covers N s)
    (hN : 5 ≤ N) (hb : AlgebraicIndependent qbar base) (h : ∀ z ∈ s, D z = 0) :
    D piC = 0 := by
  have e (p a : ℕ) (hp : p.Prime) (hp' : p ≤ N) (ha : 0 < a) (hl : a < p) :=
    derivative_product ha hl (h _ (hs p hp hp' a ha hl))
      (h _ (hs p hp hp' (p-a) (by omega) (by omega)))
  have h2 := e 2 1 (by decide) (by omega) (by decide) (by decide)
  have h3 := e 3 1 (by decide) (by omega) (by decide) (by decide)
  have h5 := e 5 1 (by decide) hN (by decide) (by decide)
  have h5' := e 5 2 (by decide) hN (by decide) (by decide)
  norm_num only [Nat.reduceSub, natLog_one, natLog_four, sub_zero] at h2 h3 h5 h5'
  apply fixes_sixth_iff.mp
  apply eliminate (u := D (natLog 2)) (v := D (natLog 3)) (w := D (natLog 5)) (det_ne hb)
  · rw [h2, D.leibniz, smul_eq_mul]
    ring
  · rw [h3, D.leibniz, map_sub]
    simp only [smul_eq_mul]
    ring
  · rw [h5, D.leibniz, map_sub, D.leibniz, deriv_two]
    simp only [smul_eq_mul]
    ring
  · rw [h5', D.leibniz, map_sub, map_sub]
    simp only [smul_eq_mul]
    ring

end Li2Project.Height
