module

import Li2Project.Rank.Factor
import Li2Project.Rank.Reduction

open Li2Project Li2Project.Rank
open OAI.NumberTheory.Transcendence

#check @li2_landen
#check @liSymbol_landen
#check @Fixes.reduce
#check @rational_functional

example (D : CDer) (h : Fixes D) (b c : Bool) :
    D (ratValue b (-2)) = -D (ratValue c (2/3)) := by
  obtain ⟨L,e⟩ := rational_functional h
  have g := liSymbol_landen (-2)
  rw [show (-2 : ℚ) / (-2-1) = 2/3 by norm_num] at g
  rw [e, e, g, map_neg, neg_neg]

example (D : CDer) (h : Fixes D) :
    D (upper (5/3)) = -D (li2 (3/5)) := by
  have g := h.inversion (q := 5/3) (by norm_num)
  have r := (h.branch true (5/3)).trans g
  simpa [ratValue, inv_div] using r

example (D : CDer) (h : Fixes D) (b : Bool) :
    D (ratValue b 0) = 0 ∧ D (ratValue b 1) = 0 := by
  obtain ⟨L,e⟩ := rational_functional h
  simp [e]

#print axioms Li2Project.li2_landen
#print axioms Li2Project.liSymbol_inv
#print axioms Li2Project.liSymbol_landen
#print axioms Li2Project.Rank.rational_functional
