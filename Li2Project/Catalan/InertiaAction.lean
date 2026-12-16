module

public import Li2Project.Catalan.GaloisLinear

/-!
Pin down the inertia correction without a choice of a noncanonical
étale path to the boundary. Inversion carries −i to i and preserves
the Kummer transport. Reflection carries −i to 1+i and exchanges the
two letters. The determinant on the bracket is −1 for each map.
-/

public noncomputable section

namespace Li2Project.Symmetric.Etale
open OAI.NumberTheory.Transcendence Curves
open Paths Magnus
open Series (X)

variable [FreeLine] [ProGalois]
variable {a : Paths.X} {σ : Gal(ℂ/ℚ)}

theorem naturality (ha : σ (a : ℂ) = a) (f : C(Paths.X, Paths.X))
    (hf : ∀ {p q : ProPath a a}, Rel σ p q → Rel σ (p.map f) (q.map f))
    (v : Module₂) :
    push σ (f a) (f a) (induced f a v) = induced f a (push σ a a v) := by
  have e : (push σ (f a) (f a)).comp (induced f a) =
      (induced f a).comp (push σ a a) := by
    apply positiveBasis.proBetti_ext a a
    intro p
    obtain ⟨q,h⟩ := exists_rel ha ha p
    change push σ (f a) (f a) (induced f a (words p)) = induced f a (push σ a a (words p))
    exact (congrArg (push σ (f a) (f a)) (induced_words f p)).trans
      ((push_eval (hf h)).trans ((induced_words f q).symm.trans
        (congrArg (induced f a) (push_eval h).symm)))
  exact DFunLike.congr_fun e v

theorem correction_eq (hs : KummerChoice σ) (ha : σ (a : ℂ) = a)
    (f : C(Paths.X, Paths.X)) (hfa : σ (f a : ℂ) = f a)
    (hf : ∀ {p q : ProPath a a}, Rel σ p q → Rel σ (p.map f) (q.map f)) :
    induced f a (X false) [false] * correction σ (f a) false +
        induced f a (X false) [true] * correction σ (f a) true =
      correction σ a false *
        (induced f a (X false) [false] * induced f a (X true) [true] -
         induced f a (X true) [false] * induced f a (X false) [true]) := by
  have e := naturality ha f hf (X false)
  rw [push_loop hs hfa, push_X hs ha, map_add, map_smul, add_right_inj] at e
  have e' := congrArg (fun v : Module₂ => v [false,true]) e
  rw [skew_01, Series.smul_apply, skew, map_sub, induced_mul, induced_mul, smul_eq_mul,
    Series.sub_apply, mul_pair, mul_pair] at e'
  simpa only [induced_nil, Series.X_apply_nil, mul_zero, zero_mul, add_zero, zero_add] using e'

theorem correction_one (hs : KummerChoice σ) : correction σ x true = 0 := by
  have hfx : σ (invert x : ℂ) = invert x := by rw [invert_x]; exact hs.fixes_I
  have e := correction_eq hs (a := x) hs.fixes_negI invert hfx (fun h => h.invert)
  obtain ⟨q,hq⟩ := exists_rel (σ := σ) (a := x) (b := y) hs.fixes_negI hs.fixes_I
    (.of (gamma false))
  have e0 := hq.change_zero hs hs.fixes_negI hs.fixes_I
  have e1 := hq.change_one hs hs.fixes_negI hs.fixes_I
  rw [induced_invert, induced_invert, induced_invert, induced_invert, invert_x, e0, e1,
    hq.gamma_single hs, hq.gamma_single hs] at e
  simp at e
  exact e

theorem correction_zero (hs : KummerChoice σ) : correction σ x false = radialShift σ := by
  have hfx : σ (reflect x : ℂ) = reflect x := by
    rw [reflect_coe, x_coe, map_sub, map_one, hs.fixes_negI]
  have e := correction_eq hs (a := x) hs.fixes_negI reflect hfx (fun h => h.reflect)
  let p := positiveBasis.refPath x (reflect x)
  obtain ⟨q,hq⟩ := exists_rel (σ := σ) (a := x) hs.fixes_negI hfx (.of p)
  have e1 := hq.change_one hs hs.fixes_negI hfx
  rw [induced_reflect, induced_reflect, induced_reflect, induced_reflect, e1,
    correction_one hs, hq.displacement, shift_reflect hs] at e
  simp at e
  exact e.symm

theorem push_at_x (hs : KummerChoice σ) (v : Module₂) :
    push σ x x v = v + (v [false] * radialShift σ) • skew ℤ_[2] := by
  rw [push_loop hs hs.fixes_negI, correction_one hs, correction_zero hs, mul_zero, add_zero]

/-- Actual inertia, in the ambient path basis before the integral change of coordinates. -/
theorem inertia_sub (hs : KummerChoice σ) :
    push σ x x (positiveBasis.betti ℤ_[2] 2 loopZero) - positiveBasis.betti ℤ_[2] 2 loopZero =
      radialShift σ • skew ℤ_[2] := by
  rw [push_at_x hs, betti_positive ℤ_[2] _ _ _ loopZero_positive 2 (by decide),
    ite_eq_left rfl, one_mul, add_sub_cancel_left]

theorem inertia_one_fixed (hs : KummerChoice σ) :
    push σ x x (positiveBasis.betti ℤ_[2] 2 (loop true)) =
      positiveBasis.betti ℤ_[2] 2 (loop true) := by
  rw [push_at_x hs, betti_positive ℤ_[2] _ _ _ (loop_positive _) 2 (by decide),
    ite_eq_right (by decide), zero_mul, zero_smul, add_zero]

end Li2Project.Symmetric.Etale
