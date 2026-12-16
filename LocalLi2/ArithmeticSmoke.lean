module

import Li2Project.Arithmetic.AllSymbols
import Li2Project.Arithmetic.Height
import Li2Project.Arithmetic.SymbolZero

open Li2Project

open Lean in
run_cmd do
  for name in (← getEnv).header.moduleNames do
    if (`Li2Project.Analysis).isPrefixOf name || (`Mathlib.MeasureTheory).isPrefixOf name ||
        name == `Mathlib.Analysis.SpecialFunctions.Complex.Log || (`OAI).isPrefixOf name then
      throwError "Unexpected arithmetic import {name}"

example {ι J : Type} {v : ι → J → ℚ} (h : LinearIndependent ℚ v) :
    LinearIndependent ℝ (fun i j => (v i j : ℝ)) :=
  independent_rat_coordinates h

private def p3 : OddPrime := ⟨⟨3, by decide⟩, by decide⟩
private def p5 : OddPrime := ⟨⟨5, by decide⟩, by decide⟩
private def p7 : OddPrime := ⟨⟨7, by decide⟩, by decide⟩

example : commCoeff twoPrime p3.val (1/3) = 1 := by decide +kernel
example : (fun p s => commCoeff twoPrime p.val (reciprocal s) : OddPrime → OddPrime → ℤ)
    p3 p3 = 1 := by decide +kernel

example : (let f : OddPrime → OddPrime → ℤ :=
      fun p s => commCoeff twoPrime p.val (reciprocal s)
    [[f p3 p3, f p3 p5, f p3 p7], [f p5 p3, f p5 p5, f p5 p7], [f p7 p3, f p7 p5, f p7 p7]]) =
    [[1, 0, 0], [0, 2, 0], [0, 0, 1]] := by decide +kernel

example : vp twoPrime (1/2) = -1 := by decide +kernel
example : vp twoPrime 2 = 1 := by decide +kernel
example : vp twoPrime (-2) = 1 := by decide +kernel
example : vp p3.val (1/3) = -1 := by decide +kernel
example : vp twoPrime (3/2) = -1 := by decide +kernel

example : Fintype.card (FractionsThrough 4) = 3 := by
  rw [FractionsThrough.card, Finset.sum_filter]
  rfl

example : Fintype.card (ProperFractions 4) = 6 := by
  rw [ProperFractions.card]
  rfl

#print axioms Li2Project.FractionsThrough.card
#print axioms Li2Project.ProperFractions.card
#print axioms Li2Project.exists_vp_ne_zero
#print axioms Li2Project.independent_rat_coordinates
#print axioms Li2Project.commCoeff_reciprocal
#print axioms Li2Project.commCoeff_diag_ne
