module

import Li2Project.Catalan.TangentFibres
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations

open Li2Project Li2Project.Symmetric Li2Project.Symmetric.Etale
open OAI.NumberTheory.Transcendence Curves

local instance : FreeLine := FreeLine.assembled
local instance : ProGalois := ProGalois.assembled

/-- One tangent traverse, one automorphism and one actual conjugating loop
for every finite level of both Kummer towers. -/
theorem tangent_checked :
    ∃ (σ : Gal(ℂ/ℚ)) (V : Words ℂ Bool) (d : ProPath x x),
      KummerChoice σ ∧ ToZero V ∧
      hol loopZero = cut₂ (Series.antipode V * localInertia * V) ∧
      (∀ (i : Bool) (n : ℕ) (w : ℂ),
        σ (σ.symm w * rootRatio V i n) / rootRatio V i n =
          w * tateChar (2^n) (PadicInt.toZModPow n (words d [i]))) ∧
      words d [false] = 0 ∧ PadicInt.toZModPow 1 (words d [true]) = 1 ∧
      ∀ v : Module₂, words d * push σ x x v = v * words d := by
  obtain ⟨σ,hs⟩ := exists_kummerChoice
  obtain ⟨V,hV⟩ := exists_toZero
  obtain ⟨d,hw,hd⟩ := exists_conjugating_loop hs hV
  refine ⟨σ,V,d,hs,hV,hV.inertia,?_,?_,?_,hd⟩
  · intro i n w
    rw [hw]
    exact hV.displacement hs i n w
  · rw [hw,hV.shift_zero hs]
  · rw [hw,hV.odd hs]

#check @tangent_checked
#check @Li2Project.Symmetric.ToZero.swap
#check @Li2Project.Symmetric.Etale.inertia_by_loop
#print axioms Li2Project.Symmetric.ToZero.inertia
#print axioms Li2Project.Symmetric.ToZero.ratio_compatible
#print axioms Li2Project.Symmetric.ToZero.swap
#print axioms Li2Project.Symmetric.Etale.inertia_by_loop
#print axioms tangent_checked

open KummerCover

/-- Check the identities on the same finite étale fibres used in the proof.
The sign at the second puncture is fixed here independently of the abbreviation. -/
example : coordinate true = 1 - line.t := by
  simp [coordinate, unit, poleUnit_val, neg_sub]

example : coordinate false = line.t := by
  simp [coordinate, unit, poleUnit_val]

theorem cover_checked :
    ∃ (σ : Gal(ℂ/ℚ)) (V : Words ℂ Bool) (d : ProPath x x)
      (hs : KummerChoice σ) (hv : ToZero V),
      (∀ i n, transport d i n = displacement hs hv i n) ∧
      (∀ i n (w : Fibre (startUnit i) (n+1)),
        down (transport d i (n+1) w) = transport d i n (down w)) ∧
      (∀ w : Fibre (1 + Complex.I) 1, (transport d true 1 w).val = -w.val) ∧
      PadicInt.toZModPow 1 (words d [true]) = 1 ∧
      ∀ v : Module₂, words d * push σ x x v = v * words d := by
  obtain ⟨σ,hs⟩ := exists_kummerChoice
  obtain ⟨V,hv⟩ := exists_toZero
  obtain ⟨d,hw,hd⟩ := exists_conjugating_loop hs hv
  have he := exchanges_sheets hs hv hw
  exact ⟨σ,V,d,hs,hv,transport_eq hs hv hw,transport_down hs hv hw,he,odd_of_exchange he,hd⟩

#check @cover_checked
#print axioms Li2Project.Symmetric.toZero_iff
#print axioms Li2Project.Symmetric.Etale.KummerCover.toTangent_down
#print axioms Li2Project.Symmetric.Etale.KummerCover.transport_eq
#print axioms Li2Project.Symmetric.Etale.KummerCover.exchanges_sheets
#print axioms Li2Project.Symmetric.Etale.KummerCover.odd_of_exchange
#print axioms cover_checked
