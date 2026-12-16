module

public import Li2Project.Catalan.CechProjection

/-! The two outer faces contract. The middle face leaves the reduced path
of length one, and the signed vertex sum leaves the empty word. -/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Cech

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open OAI.NumberTheory.Transcendence Curves Cobar Cell
open FreeAbelianGroup (of)

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
variable {U : C} (x y : 𝟙_ C ⟶ U)

open Place

def forgetPoint (U A : C) : A ⟶ pw U 0 := toUnit A

@[simp] lemma comp_forgetPoint (U : C) {A B : C} (f : A ⟶ B) :
    f ≫ forgetPoint U B = forgetPoint U A := comp_toUnit _

@[simp] lemma forgetPoint_unit (U : C) : forgetPoint U (pw U 0) = 𝟙 _ :=
  toUnit_unique _ _

@[simp] lemma forget_vertex (A : C) (i : Fin 2) :
    forgetPoint U A ≫ vertex x y i = atVertex x y i A := rfl

def homotopyRow : ∀ i : Place, Mat (single (space U i)) (complex x y)
  | f1 => along (forgetPoint U (pw U 1)) ≫ₘ (row x y p12 - row x y p02)
  | f2 => -(along (forgetPoint U (pw U 1)) ≫ₘ row x y p02)
  | square => along (project U 1) ≫ₘ row x y f0 + along (project U 0) ≫ₘ row x y f2 -
      along (atVertex x y 0 _) ≫ₘ row x y f2
  | _ => 0

def homotopy : Mat (complex x y) (complex x y) :=
  rows (A := complex x y) (homotopyRow x y)

lemma row_homotopy (i : Place) : row x y i ≫ₘ homotopy x y = homotopyRow x y i :=
  inRow_rows (A := complex x y) (homotopyRow x y) i

lemma degree_homotopy : (homotopy x y).Degree 1 := by
  apply degree_rows
  intro i
  change (homotopyRow x y i).Degree (-(dim i : ℤ) + 1)
  have h := row_degree x y
  cases i
  · exact Mat.degree_zero
  · exact Mat.degree_zero
  · exact Mat.degree_zero
  · exact Mat.degree_zero
  · exact ((degree_along _).comp ((h p12).sub (h p02))).of_eq (by decide)
  · exact ((degree_along _).comp (h p02)).neg.of_eq (by decide)
  · exact ((((degree_along _).comp (h f0)).add ((degree_along _).comp (h f2))).sub
      ((degree_along _).comp (h f2))).of_eq (by decide)

lemma homotopy_bd : (homotopy x y).bd =
    Mat.ident _ - backMat x y ≫ₘ altMat x y := by
  rw [Mat.bd, (degree_homotopy x y).ε_eq, one_mul, Cx.sign_one, neg_one_zsmul,
    Mat.comp_neg, sub_neg_eq_add]
  apply row_ext
  intro i
  change row x y i ≫ₘ _ = row x y i ≫ₘ _
  rw [Mat.comp_add, Mat.comp_sub, Mat.comp_ident, Mat.assoc_of (row_homotopy x y i),
    Mat.assoc_of (row_back x y i), ← Mat.assoc]
  cases i <;> simp only [homotopyRow, backRow, d_p01, d_p02, d_p12, d_f0, d_f1, d_f2,
      d_square, Mat.assoc, Mat.add_comp, Mat.sub_comp, Mat.neg_comp, Mat.comp_add, Mat.comp_sub,
      Mat.comp_neg, Mat.zero_comp, Mat.comp_zero, row_homotopy, alt0, alt1, alt2, middle, box,
      Mat.ident_comp, along_comp_assoc, comp_forgetPoint, forgetPoint_unit, along_id,
      forget_vertex, edge00, edge01, edge10, edge11, edge20, edge21, comp_atVertex] <;> abel

theorem relative_retract :
    Homotopic (𝟙 (complex x y)) (projectRaw x y ≫ alternating x y) :=
  ⟨homotopy x y, degree_homotopy x y, homotopy_bd x y⟩

end Li2Project.Symmetric.Cech
