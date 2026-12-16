module

import Li2Project.Conditional.Imaginary

open Li2Project Li2Project.Imaginary OAI.NumberTheory.Transcendence
open scoped ComplexConjugate

example : P = UT3.period tatePeriod (tatePeriod/4) (logB Complex.I) (li2 Complex.I) := by
  rw [P,logI]

example :
    let V := (P * UT3.weight 2 * P⁻¹).map conj * (P * UT3.weight 2 * P⁻¹)⁻¹
    (V-1)^2 = 0 ∧ ((V-1) * P) 0 2 = -(3/2) * Complex.I * catalan ∧
    ((V-1) * P) 0 2 ≠ 0 ∧ Function.Injective (fun n : ℕ => (V^n * P) 0 2) :=
  ⟨nilpotent,displacement.1.trans shiftL_eq,displacement.2,injective⟩

#check @power
#print axioms Li2Project.Imaginary.H_eq
#print axioms Li2Project.Imaginary.U_eq
#print axioms Li2Project.Imaginary.nilpotent
#print axioms Li2Project.Imaginary.power
#print axioms Li2Project.Imaginary.displacement
#print axioms Li2Project.Imaginary.fixed_tate
#print axioms Li2Project.Imaginary.injective

example (hg : T4) (hv : ∀ p, ∃ E, PrimeVelocity p E) (n : ℕ) :
    Preserves (entries P) (entries (U^n * P)) :=
  preserves_of_pairLogs (pairLogs_of_velocity hg hv) n

#check @preserves_of_pairLogs
#print axioms Li2Project.Imaginary.logB_I
#print axioms Li2Project.Imaginary.preserves_of_pairLogs
