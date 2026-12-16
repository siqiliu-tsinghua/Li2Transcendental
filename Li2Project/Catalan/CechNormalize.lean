module

public import Li2Project.Catalan.CechHomotopy
public import OAI.NumberTheory.Transcendence.Curves.Cobar.API

/-! The projection kills the degenerate directions and the alternating
inclusion is faithful on the normalized two-step path cell. -/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Cech

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open OAI.NumberTheory.Transcendence Curves Cobar Cell
open FreeAbelianGroup (of)

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
variable {U : C} (x y : 𝟙_ C ⟶ U)

open Place

lemma reset1 : reset x (0 : Fin 1) = atVertex x y 1 _ := by
  apply one_ext
  rw [reset_get, ite_eq_left rfl, atVertex, Category.assoc, vertex_source]

lemma reset_next (i j : Fin 2) (h : i ≠ j) :
    reset x i ≫ project U j = project U j := by
  apply one_ext
  rw [Category.assoc, project_get, reset_get, ite_eq_right h.symm]

lemma reset_same (i : Fin 2) :
    reset x i ≫ project U i = atVertex x y 1 _ := by
  apply one_ext
  rw [Category.assoc, project_get, reset_get, ite_eq_left rfl, atVertex, Category.assoc,
    vertex_source]

lemma reset_first :
    reset x (0 : Fin 2) = project U 1 ≫ edge x x 0 := by
  apply two_ext
  · rw [reset_same x x, Category.assoc, edge00, comp_atVertex]
    exact congrArg (toUnit _ ≫ ·) (first_self x).symm
  · rw [reset_next x _ _ (by decide), Category.assoc, edge01, Category.comp_id]

lemma reset_second :
    reset x (1 : Fin 2) = project U 0 ≫ edge x y 2 := by
  apply two_ext
  · rw [reset_next x _ _ (by decide), Category.assoc, edge20, Category.comp_id]
  · rw [reset_same x y, Category.assoc, edge21, comp_atVertex]

lemma box_project (i : Fin 2) :
    box x y ≫ₘ along (project U i) = 0 := by
  obtain rfl | rfl := (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) i
  · simp [box]
  · simp [box]

lemma box_reset (i : Fin 2) : box x y ≫ₘ along (reset x i) = 0 := by
  obtain rfl | rfl := (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) i
  · rw [reset_first, ← along_comp, Mat.assoc_of (box_project x y 1), Mat.zero_comp]
  · rw [reset_second x y, ← along_comp, Mat.assoc_of (box_project x y 0), Mat.zero_comp]

lemma middle_reset (i : Fin 1) : middle x y ≫ₘ along (reset x i) = 0 := by
  rw [Subsingleton.elim i 0, reset1 x y]
  simp [middle]

private lemma complement_rows {k : ℕ} {A : Cell C} {m : Mat A (single (pw U k))}
    (hz : ∀ i : Fin k, m ≫ₘ along (reset x i) = 0)
    {a : single (pw U k) ⟶ single (pw U k)} (h : Complement (Block.r x) a) :
    m ≫ₘ a.mat = m := by
  induction h with
  | unit => rw [Hom.id_mat, Mat.comp_ident]
  | gen i =>
    change m ≫ₘ (𝟙 _ - singleMap (reset x i)).mat = m
    rw [Hom.sub_mat, Mat.comp_sub, Hom.id_mat, Mat.comp_ident, ← along, hz, sub_zero]
  | mul _ _ h₁ h₂ => rw [Hom.comp_mat, Mat.assoc_of h₁, h₂]

lemma p_reset {k : ℕ} (i : Fin k) :
    (Block.p x k).mat ≫ₘ along (reset x i) = 0 := by
  change (Block.p x k).mat ≫ₘ (Block.r x i).mat = 0
  rw [← Hom.comp_mat, Block.p_r, Hom.zero_mat]

lemma p_project (i : Fin 2) :
    (Block.p x 2).mat ≫ₘ along (project U i) = 0 := by
  have h : ∃ j : Fin 2, j ≠ i := exists_ne i
  obtain ⟨j, hj⟩ := h
  rw [← reset_next x j i hj, ← along_comp, Mat.assoc_of (p_reset x j), Mat.zero_comp]

lemma p_constant :
    (Block.p x 2).mat ≫ₘ along (atVertex x y 0 (pw U 2)) = 0 := by
  rw [← comp_atVertex x y (project U 0) 0, ← along_comp, Mat.assoc_of (p_project x 0),
    Mat.zero_comp]

lemma p_box : (Block.p x 2).mat ≫ₘ box x y = (Block.p x 2).mat := by
  rw [box, Mat.comp_add, Mat.comp_sub, Mat.comp_sub, Mat.comp_ident,
    ← along_comp, ← along_comp, ← along_comp, Mat.assoc_of (p_project x 1),
    Mat.assoc_of (p_project x 0), Mat.assoc_of (p_constant x y)]
  simp

lemma p_middle : (Block.p x 1).mat ≫ₘ middle x y = -(Block.p x 1).mat := by
  rw [middle, Mat.comp_sub, Mat.comp_ident, ← reset1 x y, p_reset, zero_sub]

lemma raw_reduce (k : ℕ) :
    rawRow x y k ≫ₘ (ofRaw x y 2 ≫ toRaw x y 2).mat =
      (Block.i x k ≫ Block.p x k).mat ≫ₘ rawRow x y k := by
  unfold rawRow
  rw [Hom.comp_mat, Mat.assoc_of (o_ofRaw x y 2 k), Mat.assoc, o_toRaw,
    ← Mat.assoc, ← Hom.comp_mat, Category.assoc, Iso.inv_hom_id_assoc]

lemma project_reduced : projectRaw x y ≫ ofRaw x y 2 ≫ toRaw x y 2 = projectRaw x y := by
  apply Hom.mat_injective
  rw [Hom.comp_mat, projectRaw_mat]
  apply row_ext
  intro i
  change row x y i ≫ₘ _ = row x y i ≫ₘ _
  rw [Mat.assoc_of (row_back x y i), row_back]
  cases i <;> simp only [backRow, Mat.zero_comp, Mat.assoc, raw_reduce]
  · change (𝟙 _ ≫ 𝟙 (single (pw U 0))).mat ≫ₘ _ = _
    rw [Category.id_comp, Hom.id_mat, Mat.ident_comp]
  · rw [Mat.assoc_of (complement_rows x (middle_reset x y) (Block.complementary x 1))]
  · rw [Mat.assoc_of (complement_rows x (box_reset x y) (Block.complementary x 2))]

lemma alt_back0 : rawRow x y 0 ≫ₘ altMat x y ≫ₘ backMat x y = rawRow x y 0 := by
  rw [Mat.assoc_of (alt0 x y)]
  simp only [Mat.add_comp, Mat.sub_comp, row_back, backRow, sub_zero, add_zero]

lemma alt_back1 : rawRow x y 1 ≫ₘ altMat x y ≫ₘ backMat x y =
    -(middle x y ≫ₘ rawRow x y 1) := by
  rw [Mat.assoc_of (alt1 x y)]
  simp only [Mat.add_comp, Mat.sub_comp, row_back, backRow, zero_sub, add_zero]

lemma alt_back2 : rawRow x y 2 ≫ₘ altMat x y ≫ₘ backMat x y =
    box x y ≫ₘ rawRow x y 2 := by
  rw [Mat.assoc_of (alt2 x y), row_back]
  rfl

lemma reduced_alternating :
    toRaw x y 2 ≫ alternating x y ≫ projectRaw x y = toRaw x y 2 := by
  apply Hom.mat_injective
  rw [Hom.comp_mat, Hom.comp_mat, alternating_mat, projectRaw_mat]
  refine (Cobar.frame x 2 (Cobar.point y)).preExt_low fun k hk => ?_
  rw [Mat.assoc_of (o_toRaw x y 2 k), o_toRaw, Mat.assoc, Hom.comp_mat, Mat.assoc, Mat.assoc]
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · rw [alt_back0]
  · rw [alt_back1, Mat.comp_neg, Mat.assoc_of (p_middle x y), Mat.neg_comp, neg_neg]
  · rw [alt_back2, Mat.assoc_of (p_box x y)]

def fromPath : Cobar.path x y 2 ⟶ complex x y :=
  toRaw x y 2 ≫ alternating x y

def toPath : complex x y ⟶ Cobar.path x y 2 :=
  projectRaw x y ≫ ofRaw x y 2

theorem path_homotopy :
    Homotopic (𝟙 (Cobar.path x y 2)) (fromPath x y ≫ toPath x y) := by
  rw [fromPath, toPath, Category.assoc, ← Category.assoc (alternating x y),
    ← Category.assoc, reduced_alternating]
  exact raw_retract x y 2

theorem cech_homotopy :
    Homotopic (𝟙 (complex x y)) (toPath x y ≫ fromPath x y) := by
  rw [toPath, fromPath, Category.assoc, ← Category.assoc (ofRaw x y 2),
    ← Category.assoc, project_reduced]
  exact relative_retract x y

end Li2Project.Symmetric.Cech
