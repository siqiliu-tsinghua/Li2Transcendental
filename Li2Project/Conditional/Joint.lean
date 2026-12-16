module

public import Li2Project.Algebra.JointFamily
public import Li2Project.Conditional.Geometric
public import Li2Project.Catalan.Series

/-! The prime directions annihilate Catalan's constant. Thus the two
indexed families in T3 and T4 can also be combined with a single copy of π. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence Complex

variable {p : Nat.Primes} {E : CDer}

theorem PrimeVelocity.catalan_fixed (h : PrimeVelocity p E) : E (catalan : ℂ) = 0 := by
  have hI := h.2 I (isIntegral_I ℚ) I_ne_zero (by simp [OffCut])
  have hd : E (log I) = 0 := by
    rw [log_I]
    change E (piC / 2 * I) = 0
    simp [E.leibniz,E.leibniz_div,h.1.1,deriv_two,deriv_I]
  have hc : E 48 = 0 := by simpa using E.map_natCast 48
  rw [li2_I,hd,zero_mul] at hI
  simpa [E.leibniz,E.leibniz_div,pow_two,hc,h.1.1,deriv_I,I_ne_zero] using hI

theorem PrimeVelocity.pair_fixed (h : PrimeVelocity p E) (i : Option Unit) :
    E (piPair catalan i) = 0 := by
  cases i
  · exact h.1.1
  · exact h.catalan_fixed

theorem pairLogs_of_velocity (hg : T4) (hv : ∀ p, ∃ E, PrimeVelocity p E) :
    AlgebraicIndependent qbar pairLogs := by
  apply independent_sum_of_derivations hg
  intro p
  obtain ⟨E,he⟩ := hv p
  refine ⟨E,he.pair_fixed,?_,?_⟩
  · rw [he.1.2,ite_eq_left rfl]; exact one_ne_zero
  · intro j hj
    rw [he.1.2,ite_eq_right hj.symm]

theorem joint_of_velocity (hg : T4) (hv : ∀ p, ∃ E, PrimeVelocity p E) :
    AlgebraicIndependent qbar joint := by
  obtain ⟨D,hd⟩ := hv twoPrime
  apply independent_sum_of_derivations (pairLogs_of_velocity hg hv)
  intro p
  obtain ⟨E,he⟩ := hv p.val
  refine ⟨⁅D,E⁆,?_,?_,?_⟩
  · rintro (i|r)
    · change ⁅D,E⁆ (piPair catalan i) = 0
      rw [Derivation.commutator_apply,hd.pair_fixed,he.pair_fixed,map_zero,map_zero,sub_zero]
    · exact hd.1.commutator_base he.1 (some r)
  · rw [commutator_family hd.toAction he.toAction,ite_eq_left rfl]
    exact_mod_cast (diagValue_pos p).ne'
  · intro s hs
    rw [commutator_family hd.toAction he.toAction,ite_eq_right hs.symm]

end Li2Project
