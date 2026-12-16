module

public import Li2Project.Catalan.CechNormalize
public import Li2Project.Catalan.CechPair
public import OAI.NumberTheory.Transcendence.Curves.Cobar.Rank
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Local

/-!
Cohomology of the relative cell with three boundary faces. After a shift
by two, the square is in degree zero, the faces in degree one and their
pairwise intersections in degree two. The normalized path cohomology in
degree zero identifies with degree two of this relative complex.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Cellular

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence Cell

/-- The chain map from the normalized path cell to the relative cell. -/
def toRelative : cell ⟶ relativeCell :=
  mapMap (SmFT.forget K) (Cech.fromPath source target)

/-- Fold the three faces back into the normalized path cell. -/
def fromRelative : relativeCell ⟶ cell :=
  mapMap (SmFT.forget K) (Cech.toPath source target)

theorem path_inverse : Homotopic (𝟙 cell) (toRelative ≫ fromRelative) := by
  unfold toRelative fromRelative cell relativeCell pathCell relative
  rw [← mapMap_comp, ← mapMap_id]
  exact (Cech.path_homotopy source target).mapMap (SmFT.forget K)

theorem relative_inverse : Homotopic (𝟙 relativeCell) (fromRelative ≫ toRelative) := by
  unfold toRelative fromRelative cell relativeCell pathCell relative
  rw [← mapMap_comp, ← mapMap_id]
  exact (Cech.cech_homotopy source target).mapMap (SmFT.forget K)

section
variable (s : K →+* ℂ) (R : Type) [Ring R] (i : ℤ)

def betti : cell.HB (Sp.pt s) R i ≃ₗ[R] relativeCell.HB (Sp.pt s) R i :=
  LinearEquiv.ofLinearMap (pullB (Sp.pt s) R i fromRelative) (pullB (Sp.pt s) R i toRelative)
    (by
      ext v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, pullB]
      rw [← pullS_comp_apply, pullS_apply, ← relative_inverse.pull_H, ← pullS_apply, pullS_id]
      rfl)
    (by
      ext v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, pullB]
      rw [← pullS_comp_apply, pullS_apply, ← path_inverse.pull_H, ← pullS_apply, pullS_id]
      rfl)

def deRham : cell.HD i ≃ₗ[K] relativeCell.HD i :=
  LinearEquiv.ofLinearMap (pullD i fromRelative) (pullD i toRelative)
    (by
      ext v
      rw [LinearMap.comp_apply, ← pullD_comp_apply, pullD_apply, ← relative_inverse.pull_H,
        ← pullD_apply, pullD_id])
    (by
      ext v
      rw [LinearMap.comp_apply, ← pullD_comp_apply, pullD_apply, ← path_inverse.pull_H,
        ← pullD_apply, pullD_id])

/-- Standard relative cohomological indexing. -/
abbrev pairCell := relativeCell.shift 2

theorem indexing :
    pairCell.deg Cech.Place.square = 0 ∧
    pairCell.deg Cech.Place.f0 = 1 ∧ pairCell.deg Cech.Place.f1 = 1 ∧
    pairCell.deg Cech.Place.f2 = 1 ∧
    pairCell.deg Cech.Place.p01 = 2 ∧ pairCell.deg Cech.Place.p02 = 2 ∧
    pairCell.deg Cech.Place.p12 = 2 := by
  decide

def bettiH2 : cell.HB (Sp.pt s) R 0 ≃ₗ[R] pairCell.HB (Sp.pt s) R 2 :=
  (betti s R 0).trans (relativeCell.shiftB (Sp.pt s) R (show (2 : ℤ) + 0 = 2 from rfl)).symm

def deRhamH2 : cell.HD 0 ≃ₗ[K] pairCell.HD 2 :=
  (deRham 0).trans (relativeCell.shiftD (show (2 : ℤ) + 0 = 2 from rfl)).symm

end
end Li2Project.Symmetric.Cellular
