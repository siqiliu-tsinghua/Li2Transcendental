module

import Li2Project.Dilog.Algebraic
import Li2Project.Dilog.Multiplicative
import Mathlib.Analysis.Complex.IsIntegral

open Li2Project
local notation "k" => algebraicClosure ℚ ℂ

#check @logList_independent_iff
#check @log_projection
#check @independent_logOrDilog
#check @pi_li2_algebraic_iff
#check @pi_upper_algebraic_iff

example : T2Iff := t2_iff

example : ¬AlgebraicIndependent k (piPair (upper (-1))) := by
  exact fun h => ((t2_iff _ (isAlgebraic_one.neg)).2.mp h).2.2 rfl

example {ι : Type*} (z : ι → ℂ) (b : ι → Bool) (ha : ∀ i, IsAlgebraic ℚ (z i))
    (h0 : ∀ i, z i ≠ 0)
    (h : ∀ (s : Finset ι) (c : ι → ℤ), ∏ i ∈ s, z i ^ c i = 1 → ∀ i ∈ s, c i = 0) :
    AlgebraicIndependent k (Sum.elim (piPair catalan)
      (fun i => if b i then upper (z i) else li2 (z i))) :=
  independent_dilogs ha ⟨h0,h⟩ b

example : AlgebraicIndependent k (piPair (li2 (1 + Complex.I))) := by
  apply (pi_li2_algebraic_iff
    (isAlgebraic_one.add (Complex.isIntegral_I ℚ).isAlgebraic)).mpr
  norm_num [Complex.ext_iff]

example {x : ℂ} (hx : x^2 = 2) :
    AlgebraicIndependent k (piPair (li2 x)) ∧ AlgebraicIndependent k (piPair (upper x)) := by
  have ha : IsAlgebraic ℚ x := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [hx, show (2 : ℂ) = 1+1 by norm_num]
    exact isAlgebraic_one.add isAlgebraic_one
  exact t2_algebraic ha (fun h => by rw [h] at hx; norm_num at hx)
    (fun h => by rw [h] at hx; norm_num at hx)
    (fun h => by rw [h] at hx; norm_num at hx)

example : AlgebraicIndependent k (piPair (upper (Real.sqrt 2))) := by
  have hs : ((Real.sqrt 2 : ℂ))^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  have ha : IsAlgebraic ℚ (Real.sqrt 2 : ℂ) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [hs, show (2 : ℂ) = 1+1 by norm_num]
    exact isAlgebraic_one.add isAlgebraic_one
  apply (pi_upper_algebraic_iff ha).mpr
  exact ⟨fun h => by rw [h] at hs; norm_num at hs,
    fun h => by rw [h] at hs; norm_num at hs, fun h => by rw [h] at hs; norm_num at hs⟩

#print axioms Li2Project.logList_independent_iff
#print axioms Li2Project.log_projection
#print axioms Li2Project.independent_logOrDilog
#print axioms Li2Project.independent_dilogs
#print axioms Li2Project.t2_algebraic
#print axioms Li2Project.t2_iff
#print axioms Li2Project.pi_li2_algebraic_iff
#print axioms Li2Project.pi_upper_algebraic_iff
