module

import Li2Project.Catalan.MagnusParity
import Li2Project.Catalan.KummerParity
open Li2Project Li2Project.Magnus Li2Project.Symmetric
open OAI.NumberTheory.Transcendence Curves Schanuel.Kummer Complex

#check @magnus_parity_of_transport
#print axioms Li2Project.Magnus.bracket
#print axioms Li2Project.Magnus.conjugate_sub
#print axioms Li2Project.Magnus.transport_sub
#print axioms Li2Project.Magnus.iterate_translation
#print axioms Li2Project.Magnus.magnus_parity_of_transport

example : ∃ σ : Gal(ℂ/ℚ), KummerChoice σ ∧ ∀ H : M ℤ_[2],
    step H (shift σ (logB (-I)) (logB (-I))) [false,true] ≠ 0 := by
  obtain ⟨σ, h⟩ := exists_kummerChoice
  refine ⟨σ, h, fun H he => ?_⟩
  have hf := congrArg (PadicInt.toZModPow 1) he
  rw [step_pair, map_add, map_mul, h.logB_odd, map_ofNat, map_zero,
    show (2 : ZMod (2 ^ 1)) = 0 by decide, zero_mul, zero_add] at hf
  exact (by decide : (1 : ZMod (2 ^ 1)) ≠ 0) hf
