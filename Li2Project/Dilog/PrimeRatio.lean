module

public import Li2Project.Conditional.Joint
public import Li2Project.Arithmetic.PrimeRatio
public import Li2Project.Dilog.Joint
import Li2Project.Orbit.Derivations

/-!
A further simultaneous test of the prime directions: the same independent
family can include all ratios p/q of odd primes satisfying p < q < 2p.
Only one copy of each logarithm and of π is used.
-/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence

abbrev JointIndex := (Option Unit ⊕ Nat.Primes) ⊕ OddPrime

def withPrimeRatios : JointIndex ⊕ PrimeRatio → ℂ :=
  Sum.elim joint (fun x => li2 x.arg)

namespace PrimeRatio

variable {x : PrimeRatio} {D E : CDer}

theorem commutator_joint (hD : PrimeVelocity x.num.val D) (hE : PrimeVelocity x.den.val E)
    (i : JointIndex) : ⁅D,E⁆ (joint i) = 0 := by
  rcases i with ((i|p)|s)
  · change ⁅D,E⁆ (piPair catalan i) = 0
    rw [Derivation.commutator_apply,hD.pair_fixed,hE.pair_fixed,map_zero,map_zero,sub_zero]
  · exact hD.1.commutator_base hE.1 (some p)
  · have h := hD.toAction.commutator hE.toAction (reciprocal_pos s).ne' (reciprocal_lt_one s).ne
    rw [kills_reciprocal] at h
    simpa [joint, family, reciprocal] using h

theorem commutator_arg (hD : PrimeVelocity x.num.val D) (hE : PrimeVelocity x.den.val E)
    (y : PrimeRatio) : ⁅D,E⁆ (li2 y.arg) = if x = y then -1 else 0 := by
  rw [hD.toAction.commutator hE.toAction y.arg_pos.ne' y.arg_lt_one.ne, diagonal]
  split <;> simp

theorem isolates (x : PrimeRatio) : ∃ F : CDer, (∀ i, F (joint i) = 0) ∧
    ∀ y : PrimeRatio, F (li2 y.arg) = if x = y then -1 else 0 := by
  obtain ⟨D,hd⟩ := prime_velocity x.num.val
  obtain ⟨E,he⟩ := prime_velocity x.den.val
  exact ⟨⁅D,E⁆,commutator_joint (x := x) hd he,commutator_arg (x := x) hd he⟩

end PrimeRatio

theorem withPrimeRatios_independent :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) withPrimeRatios := by
  apply independent_sum_of_derivations joint_independent
  intro x
  obtain ⟨F,hj,hf⟩ := x.isolates
  refine ⟨F,hj,?_,fun y h => ?_⟩
  · rw [hf, ite_eq_left rfl]
    exact neg_ne_zero.mpr one_ne_zero
  · rw [hf, ite_eq_right h.symm]

end Li2Project
