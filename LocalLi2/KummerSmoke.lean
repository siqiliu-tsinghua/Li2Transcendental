module

import Li2Project.Catalan.KummerParity

open Li2Project Li2Project.Symmetric
open OAI.NumberTheory.Transcendence Schanuel.Kummer Complex

#check @KummerChoice.fixes_K₂
#check @KummerChoice.swap
#check @KummerChoice.cyclotomic
#check @KummerChoice.shift_A
#check @KummerChoice.shift_B
#check @KummerChoice.radial_odd
#print axioms Li2Project.Symmetric.exists_kummerChoice
#print axioms Li2Project.Symmetric.KummerChoice.fixes_K₂
#print axioms Li2Project.Symmetric.KummerChoice.swap
#print axioms Li2Project.Symmetric.KummerChoice.cyclotomic
#print axioms Li2Project.Symmetric.KummerChoice.shift_A
#print axioms Li2Project.Symmetric.KummerChoice.shift_B
#print axioms Li2Project.Symmetric.KummerChoice.radial_odd

example : ∃ σ : Gal(ℂ/ℚ), galRes σ ∈ K₂.fixingSubgroup ∧
    (∀ w : ℂ, w ^ 2 = 1 + I → σ w = -w) ∧ χ σ = 1 ∧
    (∀ z, exp z = I / (-I) → shift σ z z = 0) ∧
    (∀ z, exp z = (1-I) / (1+I) → shift σ z z = 0) ∧
    PadicInt.toZModPow 1 (shift σ (logB (-I)) (logB (-I))) = 1 := by
  obtain ⟨σ, h⟩ := exists_kummerChoice
  exact ⟨σ, h.fixes_K₂, fun _ => h.swap, h.cyclotomic, fun _ => h.shift_A,
    fun _ => h.shift_B, h.logB_odd⟩
