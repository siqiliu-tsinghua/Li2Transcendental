module

public import Li2Project.Catalan.Cech

/-! Elementary row operations for the relative cell and the raw path cell. -/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Cech

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open OAI.NumberTheory.Transcendence Curves Cobar Cell
open FreeAbelianGroup (of)

variable {C : Type*} [Category* C]

section Rows
variable {A B D : Cell C} {X Y Z : C}

def along (u : X ⟶ Y) := (singleMap u).mat

lemma degree_along (u : X ⟶ Y) : (along u).Degree 0 := Hom.degree_mat _

@[simp] lemma along_id (X : C) : along (𝟙 X) = Mat.ident (single X) := by
  rw [along, singleMap_id, Hom.id_mat]

@[simp] lemma along_comp (u : X ⟶ Y) (v : Y ⟶ Z) :
    along u ≫ₘ along v = along (u ≫ v) := by
  rw [along, along, along, singleMap_comp, Hom.comp_mat]

@[simp] lemma along_comp_assoc (u : X ⟶ Y) (v : Y ⟶ Z) (m : Mat (single Z) D) :
    along u ≫ₘ along v ≫ₘ m = along (u ≫ v) ≫ₘ m :=
  Mat.assoc_of (along_comp u v) m

def inRow (A : Cell C) (i : A.ι) : Mat (single (A.X i)) A :=
  ⟨fun _ j => ZArrow.delta A.X i j⟩

lemma inRow_comp (i : A.ι) (f : Mat A B) (t : Unit) (j : B.ι) :
    (inRow A i ≫ₘ f).f t j = f.f i j :=
  ZArrow.delta_comp A.X (fun k => f.f k j) i

lemma along_inRow (i : A.ι) (u : X ⟶ A.X i) (t : Unit) (j : A.ι) :
    (along u ≫ₘ inRow A i).f t j = ZArrow.comp (of u) (ZArrow.delta A.X i j) := by
  let : Unique (single (A.X i)).ι := inferInstanceAs (Unique Unit)
  rw [Mat.comp_f, Fintype.sum_unique]
  rfl

lemma degree_inRow (A : Cell C) (i : A.ι) : (inRow A i).Degree (A.deg i) := by
  intro _ j h
  exact ZArrow.delta_of_ne A.X (fun e => by subst j; exact h (sub_zero _))

lemma row_ext {f g : Mat A B} (h : ∀ i, inRow A i ≫ₘ f = inRow A i ≫ₘ g) : f = g := by
  refine Mat.ext fun i j => ?_
  rw [← inRow_comp i f (), ← inRow_comp i g (), h]

def rows (r : ∀ i : A.ι, Mat (single (A.X i)) B) : Mat A B :=
  ⟨fun i j => (r i).f () j⟩

@[simp] lemma inRow_rows (r : ∀ i : A.ι, Mat (single (A.X i)) B) (i : A.ι) :
    inRow A i ≫ₘ rows r = r i :=
  Mat.ext fun t j => by cases t; exact inRow_comp i (rows r) () j

lemma degree_rows {r : ∀ i : A.ι, Mat (single (A.X i)) B} {k : ℤ}
    (h : ∀ i, (r i).Degree (A.deg i + k)) : (rows r).Degree k := by
  intro i j he
  exact h i () j (by change B.deg j - 0 ≠ A.deg i + k; omega)

end Rows

variable [CartesianMonoidalCategory C] {U : C} (x y : 𝟙_ C ⟶ U)

open Place

abbrev row (i : Place) : Mat (single (space U i)) (complex x y) :=
  inRow (complex x y) i

lemma row_degree (i : Place) : (row x y i).Degree (-(dim i : ℤ)) :=
  degree_inRow _ _

lemma row_d (i : Place) (t : Unit) (j : Place) :
    (row x y i ≫ₘ (complex x y).differential).f t j = boundary x y i j :=
  inRow_comp _ _ _ _

lemma along_row {X : C} (i : Place) (u : X ⟶ space U i) (t : Unit) (j : Place) :
    (along u ≫ₘ row x y i).f t j =
      ZArrow.comp (of u) (ZArrow.delta (space U) i j) :=
  along_inRow (A := complex x y) i u t j

lemma d_p01 : row x y p01 ≫ₘ (complex x y).differential =
    along (vertex x y 0) ≫ₘ row x y f0 - along (vertex x y 0) ≫ₘ row x y f1 := by
  refine Mat.ext fun (t : Unit) (j : Place) => ?_
  rw [row_d, Mat.sub_f, along_row x y f0 (vertex x y 0) t j, along_row x y f1 (vertex x y 0) t j]
  cases j <;> simp [boundary]

lemma d_p02 : row x y p02 ≫ₘ (complex x y).differential =
    along (vertex x y 1) ≫ₘ row x y f0 - along (vertex x y 0) ≫ₘ row x y f2 := by
  refine Mat.ext fun (t : Unit) (j : Place) => ?_
  rw [row_d, Mat.sub_f, along_row x y f0 (vertex x y 1) t j, along_row x y f2 (vertex x y 0) t j]
  cases j <;> simp [boundary]

lemma d_p12 : row x y p12 ≫ₘ (complex x y).differential =
    along (vertex x y 1) ≫ₘ row x y f1 - along (vertex x y 1) ≫ₘ row x y f2 := by
  refine Mat.ext fun (t : Unit) (j : Place) => ?_
  rw [row_d, Mat.sub_f, along_row x y f1 (vertex x y 1) t j, along_row x y f2 (vertex x y 1) t j]
  cases j <;> simp [boundary]

lemma d_f0 : row x y f0 ≫ₘ (complex x y).differential =
    along (edge x y 0) ≫ₘ row x y square := by
  refine Mat.ext fun (t : Unit) (j : Place) => ?_
  rw [row_d, along_row x y square (edge x y 0) t j]
  cases j <;> simp [boundary]

lemma d_f1 : row x y f1 ≫ₘ (complex x y).differential =
    along (edge x y 1) ≫ₘ row x y square := by
  refine Mat.ext fun (t : Unit) (j : Place) => ?_
  rw [row_d, along_row x y square (edge x y 1) t j]
  cases j <;> simp [boundary]

lemma d_f2 : row x y f2 ≫ₘ (complex x y).differential =
    along (edge x y 2) ≫ₘ row x y square := by
  refine Mat.ext fun (t : Unit) (j : Place) => ?_
  rw [row_d, along_row x y square (edge x y 2) t j]
  cases j <;> simp [boundary]

lemma d_square : row x y square ≫ₘ (complex x y).differential =
    0 := by
  refine Mat.ext fun (t : Unit) (j : Place) => ?_
  rw [row_d, Mat.zero_f]
  cases j <;> simp [boundary]

end Li2Project.Symmetric.Cech
