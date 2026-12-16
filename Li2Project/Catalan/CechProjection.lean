module

public import Li2Project.Catalan.CechRaw
public import Li2Project.Catalan.CechCorners

/-! An explicit projection from the relative Čech cell to the raw path cell.
On the square it kills the two outside faces by inclusion-exclusion. -/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Cech

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open OAI.NumberTheory.Transcendence Curves Cobar Cell
open FreeAbelianGroup (of)

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
variable {U : C} (x y : 𝟙_ C ⟶ U)

open Place

@[simp] lemma constant02 (A : C) :
    atVertex x y 1 A ≫ edge x y 0 = atVertex x y 0 A ≫ edge x y 2 := by
  rw [atVertex, Category.assoc, corner02, ← Category.assoc]
  rfl

@[simp] lemma constant12 (A : C) :
    atVertex x y 1 A ≫ edge x y 1 = atVertex x y 1 A ≫ edge x y 2 := by
  rw [atVertex, Category.assoc, corner12, ← Category.assoc]

def middle : Mat (single (pw U 1)) (single (pw U 1)) :=
  along (atVertex x y 1 _) - Mat.ident _

def box : Mat (single (pw U 2)) (single (pw U 2)) :=
  Mat.ident _ - along (project U 1 ≫ edge x y 0) - along (project U 0 ≫ edge x y 2) +
    along (atVertex x y 0 _ ≫ edge x y 2)

lemma degree_middle : (middle x y).Degree 0 :=
  (degree_along _).sub Mat.degree_ident

lemma degree_box : (box x y).Degree 0 :=
  ((Mat.degree_ident.sub (degree_along _)).sub (degree_along _)).add (degree_along _)

lemma vertex0_middle :
    along (vertex x y 0) ≫ₘ middle x y = along (vertex x y 1) - along (vertex x y 0) := by
  simp [middle]

lemma vertex1_middle : along (vertex x y 1) ≫ₘ middle x y = 0 := by
  simp [middle]

lemma edge0_box : along (edge x y 0) ≫ₘ box x y = 0 := by
  simp [box]

lemma edge2_box : along (edge x y 2) ≫ₘ box x y = 0 := by
  simp [box]

lemma edge1_box : along (edge x y 1) ≫ₘ box x y =
    middle x y ≫ₘ (along (edge x y 0) - along (edge x y 1) + along (edge x y 2)) := by
  simp [box, middle]
  abel

def backRow : ∀ i : Place, Mat (single (space U i)) (raw x y)
  | p01 => rawRow x y 0
  | f1 => middle x y ≫ₘ rawRow x y 1
  | square => box x y ≫ₘ rawRow x y 2
  | _ => 0

def backMat : Mat (complex x y) (raw x y) :=
  rows (A := complex x y) (backRow x y)

lemma row_back (i : Place) : row x y i ≫ₘ backMat x y = backRow x y i :=
  inRow_rows (A := complex x y) (backRow x y) i

lemma degree_back : (backMat x y).Degree 0 := by
  apply degree_rows
  intro i
  change (backRow x y i).Degree (-(dim i : ℤ) + 0)
  cases i
  · exact rawRow_degree x y 0
  · exact Mat.degree_zero
  · exact Mat.degree_zero
  · exact Mat.degree_zero
  · exact ((degree_middle x y).comp (rawRow_degree x y 1)).of_eq (by decide)
  · exact Mat.degree_zero
  · exact ((degree_box x y).comp (rawRow_degree x y 2)).of_eq (by decide)

lemma back_comm : backMat x y ≫ₘ (raw x y).differential =
    (complex x y).differential ≫ₘ backMat x y := by
  apply row_ext
  intro i
  change row x y i ≫ₘ _ = row x y i ≫ₘ _
  rw [Mat.assoc_of (row_back x y i), ← Mat.assoc]
  cases i <;> simp only [backRow, d_p01, d_p02, d_p12, d_f0, d_f1, d_f2, d_square,
      Mat.sub_comp, Mat.assoc, row_back, Mat.comp_zero, Mat.zero_comp, sub_zero, raw_d0,
      raw_d1, raw_d2]
  · rw [Mat.assoc_of (vertex0_middle x y), Mat.sub_comp]
    abel
  · rw [Mat.assoc_of (vertex1_middle x y), Mat.zero_comp]
  · rw [Mat.assoc_of (edge0_box x y), Mat.zero_comp]
  · rw [Mat.assoc_of (edge1_box x y), Mat.assoc]
  · rw [Mat.assoc_of (edge2_box x y), Mat.zero_comp]

def projectRaw : complex x y ⟶ raw x y :=
  (backMat x y).hom (degree_back x y) (by
    rw [Mat.bd, (degree_back x y).ε_eq_self, back_comm, sub_self])

lemma projectRaw_mat : (projectRaw x y).mat = backMat x y := rfl

end Li2Project.Symmetric.Cech
