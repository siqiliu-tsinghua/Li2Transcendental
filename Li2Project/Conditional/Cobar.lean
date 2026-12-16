module

public import Li2Project.Catalan.Faces
public import Li2Project.Catalan.NumberFieldFrame
public import OAI.NumberTheory.Transcendence.Curves.Cobar.ArchSpec

/-!
The ordinary two-step path cell over ℚ(i). Its normalized cochain model
is a homotopy retract of the complex of faces. Degree −2 is the square
of the punctured line. Slot zero is the later point.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Cellular
open OAI.NumberTheory.Transcendence Curves MumfordTate Groups
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open IntermediateField Arithmetic

abbrev K := ℚ⟮Complex.I⟯
def iK : K := ⟨Complex.I,mem_adjoin_simple_self _ _⟩

theorem source_away (j : Bool) : -iK ≠ punctures K j := by
  intro h
  apply (mem_poleDomain ..).mp x.property j
  exact congrArg Subtype.val h

theorem target_away (j : Bool) : iK ≠ punctures K j := by
  intro h
  apply (mem_poleDomain ..).mp y.property j
  exact congrArg Subtype.val h

abbrev line := poleSm (punctures K)
abbrev source := poleSec (punctures K) (-iK) source_away
abbrev target := poleSec (punctures K) iK target_away
def pathCell := Cobar.path source target 2
def rawCell := Cobar.Raw.cell source target 2
def cell := pathCell.map (SmFT.forget K)

theorem retract : Cell.Homotopic (𝟙 pathCell)
    (Cobar.toRaw source target 2 ≫ Cobar.ofRaw source target 2) :=
  Cobar.raw_retract source target 2

theorem square :
    rawCell.X (Cobar.Raw.idx 2 (le_refl _)) = Cobar.pw line 2 ∧
    rawCell.deg (Cobar.Raw.idx 2 (le_refl _)) = -2 := by
  refine ⟨rfl,?_⟩
  unfold rawCell
  rw [Cobar.Raw.cell_deg]
  norm_num

def slot (j : Fin 2) := Cobar.get line j
def coface (a : Fin 3) := Cobar.face (k := 1) source target a

theorem cofaces :
    coface 0 ≫ slot 0 = toUnit _ ≫ target ∧
    coface 0 ≫ slot 1 = Cobar.get line (0 : Fin 1) ∧
    coface 1 ≫ slot 0 = Cobar.get line (0 : Fin 1) ∧
    coface 1 ≫ slot 1 = Cobar.get line (0 : Fin 1) ∧
    coface 2 ≫ slot 0 = Cobar.get line (0 : Fin 1) ∧
    coface 2 ≫ slot 1 = toUnit _ ≫ source := by
  simp only [coface,slot,Cobar.face_get]
  exact ⟨Cobar.coord_zero ..,Cobar.coord_pos _ _ (0 : Fin 1),Cobar.coord_pos _ _ (0 : Fin 1),
    Cobar.coord_pos _ _ (0 : Fin 1),Cobar.coord_pos _ _ (0 : Fin 1),Cobar.coord_last ..⟩

theorem comparison_of_arch [FreeLine] (h : ArchPathRealization) :
    ∃ r : cell.Frames (algebraMap K ℂ) 0 Index, (archRule qbar |>.obj r).dual = PB.toSys := by
  obtain ⟨d,hd⟩ := h ⟨algebraMap K ℂ⟩ (punctures K) (-iK) iK source_away target_away 2
  obtain ⟨r,_,hr⟩ := hd (algebraMap K ℂ) PB PB_spec
  exact ⟨r,hr⟩

end Li2Project.Symmetric.Cellular
