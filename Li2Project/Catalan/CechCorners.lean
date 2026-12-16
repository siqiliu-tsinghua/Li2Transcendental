module

public import Li2Project.Catalan.Cech

/-! The three intersections are pullbacks, with their specified projections. -/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Cech

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open OAI.NumberTheory.Transcendence Curves Cobar Cell
open FreeAbelianGroup (of)

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
variable {U : C} (x y : 𝟙_ C ⟶ U)

def project (U : C) (i : Fin 2) : pw U 2 ⟶ pw U 1 :=
  pack fun _ => Cobar.get U i

lemma project_get (U : C) (i : Fin 2) :
    project U i ≫ Cobar.get U (0 : Fin 1) = Cobar.get U i :=
  pack_get _ _

lemma vertex_target :
    vertex x y 0 ≫ Cobar.get U (0 : Fin 1) = y := by
  rw [vertex, face_get]
  change toUnit _ ≫ y = y
  rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]

lemma vertex_source :
    vertex x y 1 ≫ Cobar.get U (0 : Fin 1) = x := by
  rw [vertex, face_get]
  change toUnit _ ≫ x = x
  rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]

lemma one_ext {A : C} {a b : A ⟶ pw U 1}
    (h : a ≫ Cobar.get U (0 : Fin 1) = b ≫ Cobar.get U (0 : Fin 1)) : a = b :=
  pw_ext fun i => Subsingleton.elim (0 : Fin 1) i ▸ h

lemma two_ext {A : C} {a b : A ⟶ pw U 2}
    (h₀ : a ≫ project U 0 = b ≫ project U 0)
    (h₁ : a ≫ project U 1 = b ≫ project U 1) : a = b := by
  refine pw_ext fun i => ?_
  rw [← project_get, ← Category.assoc, ← Category.assoc]
  obtain rfl | rfl := (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) i
  · rw [h₀]
  · rw [h₁]

def atVertex (i : Fin 2) (A : C) : A ⟶ pw U 1 :=
  toUnit _ ≫ vertex x y i

@[reassoc (attr := simp)] lemma comp_atVertex {A B : C} (f : A ⟶ B) (i : Fin 2) :
    f ≫ atVertex x y i B = atVertex x y i A := by
  rw [atVertex, ← Category.assoc, comp_toUnit]
  rfl

@[simp] lemma atVertex_unit (i : Fin 2) :
    atVertex x y i (pw U 0) = vertex x y i := by
  change toUnit (𝟙_ C) ≫ vertex x y i = vertex x y i
  rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]

@[reassoc (attr := simp)] lemma edge00 :
    edge x y 0 ≫ project U 0 = atVertex x y 0 _ := by
  apply one_ext
  rw [Category.assoc, project_get, atVertex, Category.assoc, vertex_target, edge, face_get]
  exact coord_zero ..

@[reassoc (attr := simp)] lemma edge01 :
    edge x y 0 ≫ project U 1 = 𝟙 _ := by
  apply one_ext
  rw [Category.assoc, project_get, Category.id_comp, edge, face_get]
  exact coord_pos x y (0 : Fin 1)

@[reassoc (attr := simp)] lemma edge10 :
    edge x y 1 ≫ project U 0 = 𝟙 _ := by
  apply one_ext
  rw [Category.assoc, project_get, Category.id_comp, edge, face_get]
  exact coord_pos x y (0 : Fin 1)

@[reassoc (attr := simp)] lemma edge11 :
    edge x y 1 ≫ project U 1 = 𝟙 _ := by
  apply one_ext
  rw [Category.assoc, project_get, Category.id_comp, edge, face_get]
  exact coord_pos x y (0 : Fin 1)

@[reassoc (attr := simp)] lemma edge20 :
    edge x y 2 ≫ project U 0 = 𝟙 _ := by
  apply one_ext
  rw [Category.assoc, project_get, Category.id_comp, edge, face_get]
  exact coord_pos x y (0 : Fin 1)

@[reassoc (attr := simp)] lemma edge21 :
    edge x y 2 ≫ project U 1 = atVertex x y 1 _ := by
  apply one_ext
  rw [Category.assoc, project_get, atVertex, Category.assoc, vertex_source, edge, face_get]
  exact coord_last ..

section Intersections
open Limits

variable {A : C} {a b : A ⟶ pw U 1}

lemma join01 (h : a ≫ edge x y 0 = b ≫ edge x y 1) :
    a = atVertex x y 0 A ∧ b = atVertex x y 0 A := by
  have h₀ : atVertex x y 0 A = b := by
    simpa only [Category.assoc, edge00, edge10, comp_atVertex, Category.comp_id] using
      congrArg (fun f => f ≫ project U 0) h
  have h₁ : a = b := by
    simpa only [Category.assoc, edge01, edge11, Category.comp_id] using
      congrArg (fun f => f ≫ project U 1) h
  exact ⟨h₁.trans h₀.symm, h₀.symm⟩

lemma join02 (h : a ≫ edge x y 0 = b ≫ edge x y 2) :
    a = atVertex x y 1 A ∧ b = atVertex x y 0 A := by
  constructor
  · simpa only [Category.assoc, edge01, edge21, comp_atVertex, Category.comp_id] using
      congrArg (fun f => f ≫ project U 1) h
  · simpa only [Category.assoc, edge00, edge20, comp_atVertex, Category.comp_id] using
      congrArg (fun f => f ≫ project U 0) h.symm

lemma join12 (h : a ≫ edge x y 1 = b ≫ edge x y 2) :
    a = atVertex x y 1 A ∧ b = atVertex x y 1 A := by
  have h₀ : a = b := by
    simpa only [Category.assoc, edge10, edge20, Category.comp_id] using
      congrArg (fun f => f ≫ project U 0) h
  have h₁ : a = atVertex x y 1 A := by
    simpa only [Category.assoc, edge11, edge21, comp_atVertex, Category.comp_id] using
      congrArg (fun f => f ≫ project U 1) h
  exact ⟨h₁, h₀.symm.trans h₁⟩

private lemma corner_pullback {i j : Fin 3} {k l : Fin 2}
    (e : vertex x y k ≫ edge x y i = vertex x y l ≫ edge x y j)
    (he : ∀ {A : C} {a b : A ⟶ pw U 1}, a ≫ edge x y i = b ≫ edge x y j →
      a = atVertex x y k A ∧ b = atVertex x y l A) :
    IsPullback (vertex x y k) (vertex x y l) (edge x y i) (edge x y j) :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk e (fun s => toUnit s.pt)
    (fun s => (he s.condition).1.symm) (fun s => (he s.condition).2.symm)
    (fun _ m _ _ => toUnit_unique m _))

theorem pullback01 :
    IsPullback (vertex x y 0) (vertex x y 0) (edge x y 0) (edge x y 1) :=
  corner_pullback x y (corner01 x y) (join01 x y)

theorem pullback02 :
    IsPullback (vertex x y 1) (vertex x y 0) (edge x y 0) (edge x y 2) :=
  corner_pullback x y (corner02 x y) (join02 x y)

theorem pullback12 :
    IsPullback (vertex x y 1) (vertex x y 1) (edge x y 1) (edge x y 2) :=
  corner_pullback x y (corner12 x y) (join12 x y)

/-- A common point forces the endpoints to coincide after base change to A. -/
theorem triple {c : A ⟶ pw U 1}
    (hab : a ≫ edge x y 0 = b ≫ edge x y 1)
    (hbc : b ≫ edge x y 1 = c ≫ edge x y 2) :
    toUnit A ≫ x = toUnit A ≫ y := by
  have h := (join12 x y hbc).1.symm.trans (join01 x y hab).2
  simpa only [atVertex, Category.assoc, vertex_source, vertex_target] using
    congrArg (fun f => f ≫ Cobar.get U (0 : Fin 1)) h

end Intersections

end Li2Project.Symmetric.Cech
