module

public import Li2Project.Catalan.CechRows

/-! Alternating chains send the raw path cell to the full relative cell. -/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Cech

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open OAI.NumberTheory.Transcendence Curves Cobar Cell
open FreeAbelianGroup (of)

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
variable {U : C} (x y : 𝟙_ C ⟶ U)

open Place

abbrev raw := Raw.cell x y 2
abbrev rawRow (k : ℕ) : Mat (single (pw U k)) (raw x y) :=
  (Raw.frame x y 2).o k

lemma raw_ext {A : Cell C} {f g : Mat (raw x y) A}
    (h₀ : rawRow x y 0 ≫ₘ f = rawRow x y 0 ≫ₘ g)
    (h₁ : rawRow x y 1 ≫ₘ f = rawRow x y 1 ≫ₘ g)
    (h₂ : rawRow x y 2 ≫ₘ f = rawRow x y 2 ≫ₘ g) : f = g := by
  refine (Raw.frame x y 2).preExt_low fun k hk => ?_
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exact h₀
  · exact h₁
  · exact h₂

lemma rawRow_degree (k : ℕ) : (rawRow x y k).Degree (-(k : ℤ)) :=
  (Raw.frame x y 2).degree_o k

lemma raw_boundary (k : ℕ) :
    rawRow x y k ≫ₘ (raw x y).differential =
      (Raw.d x y k).mat ≫ₘ rawRow x y (k+1) := by
  have h := Raw.slot_bd x y 2 k
  have h₀ : (single (pw U k)).differential = 0 := rfl
  rw [Mat.bd, h₀, Mat.zero_comp, sub_zero] at h
  exact h

lemma raw_d0 : rawRow x y 0 ≫ₘ (raw x y).differential =
    (along (vertex x y 0) - along (vertex x y 1)) ≫ₘ rawRow x y 1 := by
  rw [raw_boundary]
  have h : Raw.d x y 0 = singleMap (vertex x y 0) - singleMap (vertex x y 1) := by
    unfold Raw.d Betti.altSum
    rw [Fin.sum_univ_two]
    change (-1 : ℤ)^0 • singleMap (vertex x y 0) + (-1 : ℤ)^1 • singleMap (vertex x y 1) = _
    simp [sub_eq_add_neg]
  rw [h, Hom.sub_mat]
  rfl

lemma raw_d1 : rawRow x y 1 ≫ₘ (raw x y).differential =
    (along (edge x y 0) - along (edge x y 1) + along (edge x y 2)) ≫ₘ rawRow x y 2 := by
  rw [raw_boundary]
  have h : Raw.d x y 1 =
      singleMap (edge x y 0) - singleMap (edge x y 1) + singleMap (edge x y 2) := by
    unfold Raw.d Betti.altSum
    rw [Fin.sum_univ_three]
    change (-1 : ℤ)^0 • singleMap (edge x y 0) + (-1 : ℤ)^1 • singleMap (edge x y 1) +
      (-1 : ℤ)^2 • singleMap (edge x y 2) = _
    simp [sub_eq_add_neg]
  rw [h, Hom.add_mat, Hom.sub_mat]
  rfl

lemma raw_d2 : rawRow x y 2 ≫ₘ (raw x y).differential = 0 := by
  rw [raw_boundary, show rawRow x y (2+1) = 0 from (Raw.frame x y 2).o_high _ (by decide),
    Mat.comp_zero]

/-- Total oriented chains of the vertices and faces, and the identity on the square. -/
def altMat : Mat (raw x y) (complex x y) :=
  (Raw.frame x y 2).p 0 ≫ₘ (row x y p01 - row x y p02 + row x y p12) +
  (Raw.frame x y 2).p 1 ≫ₘ (row x y f0 - row x y f1 + row x y f2) +
  (Raw.frame x y 2).p 2 ≫ₘ row x y square

lemma degree_alt : (altMat x y).Degree 0 := by
  let t := Raw.frame x y 2
  have h := row_degree x y
  exact (((t.degree_p 0).comp (((h p01).sub (h p02)).add (h p12))).of_eq (by decide)).add
    (((t.degree_p 1).comp (((h f0).sub (h f1)).add (h f2))).of_eq (by decide))
    |>.add (((t.degree_p 2).comp (h square)).of_eq (by decide))

lemma alt0 : rawRow x y 0 ≫ₘ altMat x y = row x y p01 - row x y p02 + row x y p12 := by
  let t := Raw.frame x y 2
  unfold altMat rawRow
  rw [Mat.comp_add, Mat.comp_add, Mat.assoc_of (t.pair_same 0 (by decide)),
    Mat.assoc_of (t.pair_ne 0 1 (by decide)),
    Mat.assoc_of (t.pair_ne 0 2 (by decide))]
  simp

lemma alt1 : rawRow x y 1 ≫ₘ altMat x y = row x y f0 - row x y f1 + row x y f2 := by
  let t := Raw.frame x y 2
  unfold altMat rawRow
  rw [Mat.comp_add, Mat.comp_add, Mat.assoc_of (t.pair_ne 1 0 (by decide)),
    Mat.assoc_of (t.pair_same 1 (by decide)),
    Mat.assoc_of (t.pair_ne 1 2 (by decide))]
  simp

lemma alt2 : rawRow x y 2 ≫ₘ altMat x y = row x y square := by
  let t := Raw.frame x y 2
  unfold altMat rawRow
  rw [Mat.comp_add, Mat.comp_add, Mat.assoc_of (t.pair_ne 2 0 (by decide)),
    Mat.assoc_of (t.pair_ne 2 1 (by decide)),
    Mat.assoc_of (t.pair_same 2 (by decide))]
  simp

lemma alt_comm : altMat x y ≫ₘ (complex x y).differential =
    (raw x y).differential ≫ₘ altMat x y := by
  apply raw_ext
  · rw [Mat.assoc_of (alt0 x y), Mat.assoc_of (raw_d0 x y), Mat.assoc, alt1]
    simp only [Mat.add_comp, Mat.sub_comp, d_p01, d_p02, d_p12, Mat.comp_add, Mat.comp_sub]
    abel
  · rw [Mat.assoc_of (alt1 x y), Mat.assoc_of (raw_d1 x y), Mat.assoc, alt2]
    simp only [Mat.add_comp, Mat.sub_comp, d_f0, d_f1, d_f2]
  · rw [Mat.assoc_of (alt2 x y), d_square, Mat.assoc_of (raw_d2 x y), Mat.zero_comp]

def alternating : raw x y ⟶ complex x y :=
  (altMat x y).hom (degree_alt x y) (by
    rw [Mat.bd, (degree_alt x y).ε_eq_self, alt_comm, sub_self])

lemma alternating_mat : (alternating x y).mat = altMat x y := rfl

end Li2Project.Symmetric.Cech
