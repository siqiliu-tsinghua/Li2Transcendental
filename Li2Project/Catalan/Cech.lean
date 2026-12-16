module

public import OAI.NumberTheory.Transcendence.Curves.Cobar.Raw

/-!
The relative Čech cell of the two-step path. The three divisors are in
coface order (later endpoint, diagonal, earlier endpoint). Each pair has
its own point. For distinct endpoints the triple intersection is empty.
We retain the three summands in each boundary degree before normalizing.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Cech

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open OAI.NumberTheory.Transcendence Curves Cobar Cell
open FreeAbelianGroup (of)

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
variable {U : C} (x y : 𝟙_ C ⟶ U)

def vertex (i : Fin 2) : pw U 0 ⟶ pw U 1 := face (k := 0) x y i
def edge (i : Fin 3) : pw U 1 ⟶ pw U 2 := face (k := 1) x y i

lemma corner01 : vertex x y 0 ≫ edge x y 0 = vertex x y 0 ≫ edge x y 1 := by
  have h := face_face (k := 0) x y (show (0 : Fin 2) ≤ 0 by decide)
  rw [show (0 : Fin 2).castSucc = 0 from rfl, show (0 : Fin 2).succ = 1 from rfl] at h
  exact h

lemma corner02 : vertex x y 1 ≫ edge x y 0 = vertex x y 0 ≫ edge x y 2 := by
  have h := face_face (k := 0) x y (show (0 : Fin 2) ≤ 1 by decide)
  rw [show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).succ = 2 from rfl] at h
  exact h

lemma corner12 : vertex x y 1 ≫ edge x y 1 = vertex x y 1 ≫ edge x y 2 := by
  have h := face_face (k := 0) x y (show (1 : Fin 2) ≤ 1 by decide)
  rw [show (1 : Fin 2).castSucc = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl] at h
  exact h

inductive Place
  | p01 | p02 | p12 | f0 | f1 | f2 | square
  deriving DecidableEq

open Place

instance : Fintype Place where
  elems := {p01, p02, p12, f0, f1, f2, square}
  complete a := by cases a <;> simp

abbrev dim : Place → ℕ
  | p01 | p02 | p12 => 0
  | f0 | f1 | f2 => 1
  | square => 2

abbrev space (U : C) (i : Place) := pw U (dim i)

open ZArrow

/-- The incidence signs at vertices are chosen for the orientation
`p01 - p02 + p12`. All three edges map into the square by inclusion. -/
def boundary : ∀ i j : Place, space U i ⟶ℤ space U j
  | p01, f0 => of (vertex x y 0)
  | p01, f1 => -of (vertex x y 0)
  | p02, f0 => of (vertex x y 1)
  | p02, f2 => -of (vertex x y 0)
  | p12, f1 => of (vertex x y 1)
  | p12, f2 => -of (vertex x y 1)
  | f0, square => of (edge x y 0)
  | f1, square => of (edge x y 1)
  | f2, square => of (edge x y 2)
  | _, _ => 0

lemma sum_places {M : Type*} [AddCommMonoid M] (f : Place → M) :
    ∑ j, f j = f p01 + (f p02 + (f p12 + (f f0 + (f f1 + (f f2 + f square))))) := by
  have all : (Finset.univ : Finset Place) = {p01, p02, p12, f0, f1, f2, square} := by
    ext a
    cases a <;> simp
  rw [all]
  simp

lemma boundary_sq (i k : Place) :
    ∑ j, comp (boundary x y i j) (boundary x y j k) = 0 := by
  rw [sum_places]
  have hp (a : Place) : boundary x y a p01 = 0 ∧ boundary x y a p02 = 0 ∧
      boundary x y a p12 = 0 := by cases a <;> exact ⟨rfl, rfl, rfl⟩
  have hs (a : Place) : boundary x y square a = 0 := by cases a <;> rfl
  simp only [(hp i).1, (hp i).2.1, (hp i).2.2, hs, zero_comp, comp_zero, zero_add, add_zero]
  by_cases hk : k = square
  · subst k
    change comp (boundary x y i f0) (of (edge x y 0)) +
      (comp (boundary x y i f1) (of (edge x y 1)) +
       comp (boundary x y i f2) (of (edge x y 2))) = 0
    cases i
    · change comp (of (vertex x y 0)) _ + (comp (-of (vertex x y 0)) _ + comp 0 _) = 0
      rw [zero_comp, add_zero, neg_comp, of_comp_of, of_comp_of, corner01, add_neg_cancel]
    · change comp (of (vertex x y 1)) _ + (comp 0 _ + comp (-of (vertex x y 0)) _) = 0
      rw [zero_comp, zero_add, neg_comp, of_comp_of, of_comp_of, corner02, add_neg_cancel]
    · change comp 0 _ + (comp (of (vertex x y 1)) _ + comp (-of (vertex x y 1)) _) = 0
      rw [zero_comp, zero_add, neg_comp, of_comp_of, of_comp_of, corner12, add_neg_cancel]
    all_goals
      change comp 0 _ + (comp 0 _ + comp 0 _) = 0
      rw [zero_comp, zero_comp, zero_comp, add_zero, add_zero]
  · have ht : boundary x y f0 k = 0 ∧ boundary x y f1 k = 0 ∧ boundary x y f2 k = 0 := by
      cases k <;> first | exact ⟨rfl, rfl, rfl⟩ | contradiction
    simp only [ht.1, ht.2.1, ht.2.2, comp_zero, add_zero]

/-- Relative chain cell. The square is in degree −2 and the corners in degree 0. -/
@[implicit_reducible] def complex : Cell C where
  ι := Place
  deg i := -(dim i : ℤ)
  X := space U
  d := boundary x y
  d_deg i j h := by cases i <;> cases j <;> first | rfl | exact (h (by decide)).elim
  dd := boundary_sq x y

end Li2Project.Symmetric.Cech
