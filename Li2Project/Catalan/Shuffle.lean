module

public import Li2Project.Catalan.Winding

/-!
Integral shuffle identities for the multiplicative Magnus coordinates
gᵢ ↦ 1 + Xᵢ. The diagonal correction is essential over ℤ₂.
-/

@[expose] public noncomputable section

namespace Li2Project.Magnus
open OAI.NumberTheory.Transcendence Curves

variable {R : Type} [CommRing R]

def defect (u : M R) (i j : Bool) : R :=
  u [i,j] + u [j,i] + (if i = j then u [i] else 0) - u [i] * u [j]

theorem defect_mul {u v : M R} (hu : u [] = 1) (hv : v [] = 1) (i j : Bool) :
    defect (u * v) i j = defect u i j + defect v i j := by
  simp only [defect, mul_pair, mul_single, hu, hv]
  split <;> ring

theorem defect_magnus (R : Type) [CommRing R] (g : FreeGroup Bool) (i j : Bool) :
    defect (Series.magnus R (.fin 2) g) i j = 0 := by
  let F : FreeGroup Bool →* Multiplicative R := {
    toFun := fun w => Multiplicative.ofAdd (defect (Series.magnus R (.fin 2) w) i j)
    map_one' := by simp [defect]
    map_mul' := by
      intro v w
      rw [map_mul, defect_mul]
      · rfl
      · rw [← Series.aug_apply, Series.aug_magnus]
      · rw [← Series.aug_apply, Series.aug_magnus] }
  have hf : F = 1 := by
    apply FreeGroup.ext_hom
    intro k
    change Multiplicative.ofAdd (defect (Series.magnus R (.fin 2) (.of k)) i j) = 1
    cases i <;> cases j <;> cases k <;> simp [defect]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hf g)

theorem skew_diff [IsDomain R] [CharZero R] {u v : M R} (hc : u [] = v [])
    (hl : ∀ i, u [i] = v [i]) (hu : ∀ i j, defect u i j = 0)
    (hv : ∀ i j, defect v i j = 0) :
    u - v = (u [false,true] - v [false,true]) • skew R := by
  have h (i j : Bool) : u [i,j] - v [i,j] = -(u [j,i] - v [j,i]) := by
    have he := (hu i j).trans (hv i j).symm
    simp only [defect, hl] at he
    linear_combination he
  have hd (i : Bool) : u [i,i] - v [i,i] = 0 := by
    apply mul_left_cancel₀ (by norm_num : (2 : R) ≠ 0)
    linear_combination h i i
  apply ext
  · simp [hc, skew, X_mul_X]
  · intro i; simp [hl, skew, X_mul_X]
  · intro i j
    cases i <;> cases j <;> simp [skew, X_mul_X, hd]
    simpa using h true false

end Li2Project.Magnus
namespace Li2Project.Symmetric.Etale
open OAI.NumberTheory.Transcendence Curves
open Paths Magnus

variable [FreeLine] {a b : Paths.X}

theorem defect_words (p : ProPath a b) (i j : Bool) : defect (words p) i j = 0 := by
  induction p using ProPath.induction with
  | of p =>
    rw [words, PathBasis.proBetti_of]
    exact defect_magnus _ (positiveBasis.equiv p) i j
  | closed =>
    apply isClosed_eq _ continuous_const
    simp only [defect, words]
    split <;> fun_prop

theorem words_diff {p q : ProPath a b} (h : ∀ i, words q [i] = words p [i]) :
    words q - words p =
      (words q [false,true] - words p [false,true]) • skew ℤ_[2] :=
  skew_diff ((words_nil q).trans (words_nil p).symm) h (defect_words q) (defect_words p)

end Li2Project.Symmetric.Etale
