module

import Li2Project.Catalan.CechCohomology

open CategoryTheory
open OAI.NumberTheory.Transcendence Curves
open Li2Project.Symmetric
open Cellular

#check @Cech.boundary_sq
#check @Cech.pullback01
#check @Cech.pullback02
#check @Cech.pullback12
#check @Cellular.sections_ne
#check @Cellular.triple_empty

example : Fintype.card relative.ι = 7 := by
  change Fintype.card Cech.Place = 7
  decide

example : IsPullback (Cech.vertex source target 0) (Cech.vertex source target 0)
    (coface 0) (coface 1) := Cech.pullback01 source target

example : IsPullback (Cech.vertex source target 1) (Cech.vertex source target 0)
    (coface 0) (coface 2) := Cech.pullback02 source target

example : IsPullback (Cech.vertex source target 1) (Cech.vertex source target 1)
    (coface 1) (coface 2) := Cech.pullback12 source target

example {A : SmFT K} {a b c : A ⟶ Cobar.pw line 1}
    (h : a ≫ coface 0 = b ≫ coface 1) (h' : b ≫ coface 1 = c ≫ coface 2) :
    IsEmpty A.X := Cellular.triple_empty h h'

#print axioms Li2Project.Symmetric.Cech.boundary_sq
#print axioms Li2Project.Symmetric.Cech.pullback01
#print axioms Li2Project.Symmetric.Cech.pullback02
#print axioms Li2Project.Symmetric.Cech.pullback12
#print axioms Li2Project.Symmetric.Cellular.sections_ne
#print axioms Li2Project.Symmetric.Cellular.triple_empty

noncomputable section
open AlgebraicGeometry

#check @Cech.relative_retract
#check @Cech.path_homotopy
#check @Cech.cech_homotopy
#check @Cellular.bettiH2
#check @Cellular.deRhamH2

example : Cell.Homotopic (𝟙 cell) (toRelative ≫ fromRelative) := path_inverse
example : Cell.Homotopic (𝟙 relativeCell) (fromRelative ≫ toRelative) := relative_inverse

example (s : K →+* ℂ) :
    cell.HB (Sp.pt s) ℚ 0 ≃ₗ[ℚ] pairCell.HB (Sp.pt s) ℚ 2 := bettiH2 s ℚ

example : cell.HD 0 ≃ₗ[K] pairCell.HD 2 := deRhamH2

#print axioms Li2Project.Symmetric.Cech.path_homotopy
#print axioms Li2Project.Symmetric.Cech.cech_homotopy
#print axioms Li2Project.Symmetric.Cellular.indexing
#print axioms Li2Project.Symmetric.Cellular.bettiH2
#print axioms Li2Project.Symmetric.Cellular.deRhamH2
