module

public import Li2Project.Catalan.CechCorners
public import Li2Project.Conditional.Cobar
public import OAI.NumberTheory.Transcendence.Curves.Paths.BarSpec
public import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom

/-!
The relative Čech model over ℚ(i). A triple intersection cannot even
receive a compatible cone from a nonempty smooth scheme over this field.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Cellular

open OAI.NumberTheory.Transcendence Curves
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry Arithmetic

def relative := Cech.complex source target
def relativeCell := relative.map (SmFT.forget K)

private lemma different_over_point {A : SmFT K} (p : A.toSFT.pt (Sp.pt (algebraMap K ℂ))) :
    toUnit A ≫ source ≠ toUnit A ≫ target := by
  intro h
  let a := poleSol (punctures K) (-iK) source_away
  let b := poleSol (punctures K) iK target_away
  let q : (SFT.base (Sp K)).pt (Sp.pt (algebraMap K ℂ)) := (toUnit A).base.pt p
  have e : a.affSec.pt q = b.affSec.pt q := congrArg (fun f => f.base.pt p) h
  rw [SFT.basePt_unique q, Sol.affSec_pt, Sol.affSec_pt] at e
  have e' := Sol.affPt_bijective.1 e
  have ev := congrArg (fun z : Cpx K => z (L K).t) e'
  change (algebraMap K ℂ) (a (L K).t) = (algebraMap K ℂ) (b (L K).t) at ev
  have ha : a (L K).t = -iK := polePt_t ..
  have hb : b (L K).t = iK := polePt_t ..
  rw [ha, hb] at ev
  exact endpoints_ne (Subtype.ext ev)

theorem sections_ne : source ≠ target := by
  intro h
  apply different_over_point (A := 𝟙_ (SmFT K)) (SFT.basePt (Sp.pt (algebraMap K ℂ)))
  rw [h]

theorem triple_empty {A : SmFT K} {a b c : A ⟶ Cobar.pw line 1}
    (hab : a ≫ coface 0 = b ≫ coface 1) (hbc : b ≫ coface 1 = c ≫ coface 2) :
    IsEmpty A.X := by
  refine ⟨fun z => ?_⟩
  obtain ⟨p, _⟩ := Scheme.Hom.exists_geom_of_locallyClosed A.π (Sp.pt (algebraMap K ℂ))
    (show (Set.univ : Set A.X).Nonempty from ⟨z, Set.mem_univ _⟩) isOpen_univ.isLocallyClosed
  exact different_over_point (A := A) p (Cech.triple source target hab hbc)

end Li2Project.Symmetric.Cellular
