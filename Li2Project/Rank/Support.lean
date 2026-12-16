module

public import Li2Project.Rank.SymbolFamily
public import Li2Project.Conditional.Rational
public import Mathlib.LinearAlgebra.StdBasis
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-! To control the rank, only the logarithms of primes dividing the
arguments are needed. All other logarithmic directions can be removed
simultaneously, without changing any of the given dilogarithms. -/

public noncomputable section

namespace Li2Project.SymbolFamily
open OAI.NumberTheory.Transcendence IntermediateField Set

variable {ι : Type*} {x : ι → ℂ} {v : ι → SymbolSpace} {B : IntermediateField qbar ℂ}

/-- Make a derivation constant on all prime logarithms by subtracting
a combination of directions which fix every value of the family. -/
theorem descend (a : SymbolFamily x v) (hπ : piC ∈ B)
    (he : ∀ p : Nat.Primes, base (some p) ∉ B →
      ∃ D : CDer, PrimeDirection p D ∧ ∀ i, D (x i) = 0) :
    SymbolFamily x v B := by
  classical
  refine ⟨fun D hd => ?_, a.realize⟩
  choose E hE hz using he
  let T (p : Nat.Primes) : CDer := if h : base (some p) ∉ B then E p h else 0
  obtain ⟨f,hf⟩ := Fields.exists_linearMap (Pi.linearIndependent_single_one Nat.Primes ℂ)
    (fun p => D (base (some p)))
  let C := CDer.combine f T
  have h0 (z : ℂ) (h : ∀ p, T p z = 0) : C z = 0 := by
    rw [show C z = f (fun p => T p z) from rfl, show (fun p => T p z) = 0 from funext h,
      map_zero]
  have hC : Rank.Fixes (D-C) := by
    rintro (_ | p)
    · change D piC - C piC = 0
      have g : D piC = 0 := hd hπ
      rw [g, h0, sub_zero]
      intro p
      unfold T
      split
      · exact (hE _ _).1
      · rfl
    · change D (base (some p)) - C (base (some p)) = 0
      by_cases hp : base (some p) ∈ B
      · have g : D (base (some p)) = 0 := hd hp
        rw [g, h0, sub_zero]
        intro r
        unfold T
        split
        · rename_i hr
          exact ((hE r hr).2 p).trans (ite_eq_right (by rintro rfl; contradiction))
        · rfl
      · have e : (fun r => T r (base (some p))) = Pi.single p (1 : ℂ) := by
          funext r
          by_cases hex : r = p
          · subst r
            unfold T
            rw [dite_eq_left hp, (hE p hp).2, ite_eq_left rfl, Pi.single_eq_same]
          rw [Pi.single_eq_of_ne hex]
          unfold T
          split
          · exact ((hE _ _).2 _).trans (ite_eq_right hex)
          · rfl
        rw [show C (base (some p)) = f _ from CDer.combine_apply f T _, e, hf, sub_self]
  obtain ⟨L,hL⟩ := a.factor (D-C) (logField_le_constField.mpr hC)
  refine ⟨L, fun i => ?_⟩
  have c : C (x i) = 0 := by
    apply h0
    intro p
    unfold T
    split
    · exact hz _ _ _
    · rfl
  change D (x i) = _
  rw [← hL, Derivation.sub_apply, c, sub_zero]

theorem of_support {q : ι → ℚ} {b : ι → Bool}
    (a : SymbolFamily (fun i => ratValue (b i) (q i)) v)
    (act : ∀ p, ∃ D, PrimeAction p D) (hπ : piC ∈ B)
    (hs : ∀ i p, vp p (q i) ≠ 0 → base (some p) ∈ B) :
    SymbolFamily (fun i => ratValue (b i) (q i)) v B := by
  apply a.descend hπ
  intro p hp
  obtain ⟨D,hD⟩ := act p
  refine ⟨D,hD.1,fun i => ?_⟩
  exact not_ne_iff.mp (fun hn => hp (hs i p ((hD.ratValue_ne_zero_iff _ _).mp hn)))

end Li2Project.SymbolFamily
