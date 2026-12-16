module

import Li2Project.Dilog.Roots
import Li2Project.Conditional.Roots

open Li2Project OAI.NumberTheory.Transcendence
open scoped ComplexConjugate

#check @root_velocity_of_polylog
#check @pi_li2_root
#check @root_transcendental

example : Transcendental MixedTate.F1 (li2 Complex.I) := by
  apply root_transcendental
  · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨4,by decide,by
      rw [show 4 = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num⟩
  · exact fun h => one_ne_zero (α := ℝ) (by simpa using congrArg Complex.im h)
  · exact fun h => one_ne_zero (α := ℝ) (by simpa using congrArg Complex.im h)

example {z : ℂ} (hz : z ^ 7 = 1) (h1 : z ≠ 1) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (piPair (upper z)) := by
  exact (pi_li2_root (isOfFinOrder_iff_pow_eq_one.mpr ⟨7,by decide,hz⟩) h1
    (fun h => by rw [h] at hz; norm_num at hz)).2

example {z : ℂ} (hz : z.im ≠ 0) : li2 z ≠ conj (li2 z) :=
  fun e => li2_im_ne_zero hz (Complex.conj_eq_iff_im.mp e.symm)

#print axioms Li2Project.li2_im_mul_pos
#print axioms Li2Project.root_velocity_of_polylog
#print axioms Li2Project.root_transcendental
#print axioms Li2Project.pi_li2_root
