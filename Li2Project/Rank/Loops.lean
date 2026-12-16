module

public import Li2Project.Rank.Segment

/-! Transport positive inertia at either pole to an ordinary interval.
The four products give the length-two columns. -/

@[expose] public noncomputable section

namespace Li2Project.Rank
open OAI.NumberTheory.Transcendence Curves Curves.Series Curves.Tangent MixedTate
open Period

abbrev cut : Words ℂ Bool →ₐ[ℂ] TWords ℂ Bool 2 := trunc (Bound.le_top _)
def tip (i : Bool) : Endpoint ℂ := if i then finish else origin
def toTip (s : ℚ) (i : Bool) := antipode (if i then right s else left s)

def loop (s t : ℚ) (i : Bool) : Words ℂ Bool :=
  tatePeriod • ((along s t * antipode (toTip s i)) * (X i * toTip s i))

@[simp] theorem tip_at (i) : (tip i).1 = poles i := by
  cases i <;> simp [tip, origin, finish, poles]

@[simp] theorem loop_aug (s t : ℚ) (i : Bool) : aug (loop s t i) = 0 := by
  simp [loop]

variable {s t : ℚ} (hs : s ∈ Set.Ioo (0 : ℚ) 1) (ht : t ∈ Set.Ioo (0 : ℚ) 1)

include hs

theorem toTip_mem (i) : IsTraverse poles (endpoint s) (tip i) (toTip s i) := by
  cases i
  · exact (left_mem hs).antipode
  · exact (right_mem hs).antipode

include ht

theorem loop_mem (i) : cut (loop s t i) ∈ PathRat poles (endpoint s) (endpoint t) 2 := by
  have h := toTip_mem hs i
  rw [loop, map_smul, map_mul, map_mul _ (X i), cut, trunc_X,
    ← mul_smul_comm, ← smul_mul_assoc]
  exact PathRat.mul_mem (((along_mem hs ht).mul h.antipode).mem _)
    (PathRat.mul_mem (PathRat.inertia_mem _ _ _ i (tip_at i)) (h.mem _))

theorem loop_letter (i j : Bool) :
    loop s t i [j] = if j = i then tatePeriod else 0 := by
  simp [loop, mul_singleton, (along_mem hs ht).aug, (toTip_mem hs i).aug, X_apply,
    mul_ite, eq_comm]

theorem loop_two (i j k : Bool) :
    loop s t i [j,k] = tatePeriod *
      ((if j = i then toTip s i [k] else 0) +
      (if k = i then along s t [j] - toTip s i [j] else 0)) := by
  rw [loop, Series.smul_apply, two_letters, X_mul_apply_cons _ _ _ (by trivial)]
  simp [mul_singleton, (along_mem hs ht).aug, (toTip_mem hs i).aug, X_apply,
    mul_ite, sub_eq_add_neg, eq_comm, add_comm]

theorem loop_aa (i) :
    loop s t i [false,false] = if i then 0 else tatePeriod * (lp t - lp s) := by
  rw [loop_two hs ht, along_zero hs ht]
  cases i <;> simp

theorem loop_ab (i) :
    loop s t i [false,true] = tatePeriod * (if i then lp t else -lp (1-s)) := by
  rw [loop_two hs ht, along_zero hs ht]
  cases i <;> simp [toTip, right_zero hs, left_one hs]

/-- Untruncated representatives, read by the comparison only through weight two. -/
def column (s t : ℚ) : List Bool → Words ℂ Bool
  | [] => along s t
  | [i] => loop s t i
  | i :: j :: _ => loop s t i * loop s s j

theorem column_mem (w : List Bool) :
    cut (column s t w) ∈ PathRat poles (endpoint s) (endpoint t) 2 := by
  rcases w with _ | ⟨i, _ | ⟨j, w⟩⟩
  · exact (along_mem hs ht).mem _
  · exact loop_mem hs ht i
  · rw [column, map_mul]
    exact PathRat.mul_mem (loop_mem hs ht i) (loop_mem hs hs j)

theorem column_triangle (u v : List Bool) (hv : v.length ≤ 2)
    (h : u.length ≤ v.length) :
    column s t v u = if u = v then tatePeriod ^ u.length else 0 := by
  rcases v with _ | ⟨i, _ | ⟨j, _ | ⟨b, v⟩⟩⟩
  · have : u = [] := by simpa using h
    subst u
    simp [column, ← aug_apply, (along_mem hs ht).aug]
  · rcases u with _ | ⟨a, _ | ⟨b, u⟩⟩
    · simp [column, ← aug_apply]
    · simp [column, loop_letter hs ht]
    · simp at h
  · rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
    · simp [column, ← aug_apply]
    · simp [column, mul_singleton]
    · rw [column, two_letters, loop_letter hs ht, loop_letter hs hs]
      by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha, hb, pow_two]
    · simp at h
  · simp at hv

end Li2Project.Rank
