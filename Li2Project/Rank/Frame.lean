module

public import Li2Project.Rank.Loops
public import OAI.NumberTheory.Transcendence.Curves.Integrals.PathOps

/-! A triangular comparison for the ordinary interval. Its rational
span is checked against the genuine path space. -/

@[expose] public noncomputable section

namespace Li2Project.Rank
open OAI.NumberTheory.Transcendence Curves Curves.Series MixedTate
open Period

abbrev emptyW : W := ⟨[], by simp⟩
abbrev single (i : Bool) := oneWord i
abbrev row (i : Bool) : W := ⟨[false,i], by simp⟩

abbrev wt (w : W) : ℤ := w.val.length
def data (s t : ℚ) : Matrix W W ℂ := Matrix.of fun i j => column s t j.val i.val

variable {s t : ℚ} (hs : s ∈ Set.Ioo (0 : ℚ) 1) (ht : t ∈ Set.Ioo (0 : ℚ) 1)
include hs ht

theorem triangle : TriDeg wt tatePeriod (data s t) := by
  intro i j h
  change (i.val.length : ℤ) ≤ j.val.length at h
  rw [data, Matrix.of_apply, column_triangle hs ht _ _ j.isLe (by omega)]
  simp only [wt, zpow_natCast, BWord.ext_iff]

def frame (hs : s ∈ Set.Ioo (0 : ℚ) 1) (ht : t ∈ Set.Ioo (0 : ℚ) 1) : TMatrix W :=
  TMatrix.ofMatrix wt _ (triangle hs ht)

@[simp] theorem frame_deg (w) : (frame hs ht).deg w = wt w := rfl

theorem frame_apply (i j) :
    (frame hs ht).P.val i j = column s t j.val i.val := rfl

theorem frame_column (j) :
    (frame hs ht).P.val.col j = (cut (column s t j.val)).coeff := by
  funext i
  rw [coeff_eq, cut, trunc_apply _ _ i.isLe]
  rfl

theorem frame_spec [FreeLine] :
    IsWordMatrix (PathRat poles (endpoint s) (endpoint t) 2) (frame hs ht) := by
  have h : (frame hs ht).bet = (pathMatrix poles (endpoint s) (endpoint t) 2).bet := by
    apply TMatrix.bet_eq_of_col
    intro j
    rw [frame_column, pathMatrix_mem_bet]
    exact column_mem hs ht _
  have m : IsWordMatrix (Submodule.span ℚ (Set.range (wordColumn (frame hs ht))))
      (frame hs ht) := ⟨fun _ => rfl, rfl⟩
  refine ⟨fun _ => rfl, ?_⟩
  ext v
  rw [← m.mem_bet, h, pathMatrix_mem_bet]

theorem interval_spec [FreeLine] :
    IsPathMatrix poles ⟨(s : ℂ), inside hs⟩ ⟨(t : ℂ), inside ht⟩ 2 (frame hs ht) := by
  have h := frame_spec hs ht
  rw [PathRat.ordinary (inside hs) (inside ht)] at h
  exact h

end Li2Project.Rank
