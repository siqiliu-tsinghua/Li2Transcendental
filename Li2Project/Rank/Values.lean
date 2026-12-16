module

public import Li2Project.Rank.Frame

/-! The two adjacent layers of the period matrix are products of Tate
periods and logarithms. A derivation fixing these reads the mixed
entry without a correction from the inverse period matrix. -/

@[expose] public noncomputable section

namespace Li2Project.Rank
open OAI.NumberTheory.Transcendence Curves Curves.Series MixedTate Groups
open Period

variable {D : CDer}

theorem Fixes.tate (h : Fixes D) : D tatePeriod = 0 := deriv_tate h.pi

def step (s t : ℚ) (i : Bool) : ℂ :=
  if i then lp (1-t) - lp (1-s) else lp t - lp s

def edge (s t : ℚ) (b i : Bool) : ℂ :=
  if b then (if i then lp t else -lp (1-s)) else (if i then 0 else lp t - lp s)

theorem Fixes.edge_zero (h : Fixes D) (s t b i) : D (edge s t b i) = 0 := by
  cases b <;> cases i <;> simp [edge, h.log]

variable {s t : ℚ} (hs : s ∈ Set.Ioo (0 : ℚ) 1) (ht : t ∈ Set.Ioo (0 : ℚ) 1)
include hs ht

theorem frame_step (i : Bool) :
    (frame hs ht).P.val (single i) emptyW = step s t i := by
  change along s t [i] = _
  cases i
  · exact along_zero hs ht
  · exact along_one hs ht

theorem frame_edge (b i : Bool) :
    (frame hs ht).P.val (row b) (single i) = tatePeriod * edge s t b i := by
  change loop s t i [false,b] = _
  cases b
  · rw [loop_aa hs ht]
    cases i <;> simp [edge]
  · exact loop_ab hs ht i

private theorem fixed_columns (h : Fixes D) (b : Bool) (j : W) (hj : j ≠ emptyW) :
    D ((frame hs ht).P.val (row b) j) = 0 := by
  by_cases u : 2 ≤ j.val.length
  · have a := (frame hs ht).triangular (row b) j (by
      change (2 : ℤ) ≤ j.val.length
      omega)
    rw [a]
    split
    · change D (tatePeriod ^ (2 : ℤ)) = 0
      rw [show (2 : ℤ) = (↑(2 : ℕ)) from rfl, zpow_natCast]
      exact D.constField.pow_mem h.tate 2
    · exact map_zero _
  rcases j with ⟨_ | ⟨i, _ | ⟨c,w⟩⟩,hj'⟩
  · exact (hj rfl).elim
  · change D ((frame hs ht).P.val (row b) (single i)) = 0
    simp [frame_edge hs ht, D.leibniz, h.tate, h.edge_zero]
  · simp at u

theorem velocity_row (h : Fixes D) (b : Bool) :
    (frame hs ht).toSys.velocityR D (row b) emptyW =
      if b then D (li2 (s : ℂ)) - D (li2 (t : ℂ)) else 0 := by
  rw [RSys.velocityR_eq, TMatrix.toSys_P, Matrix.mul_apply,
    Finset.sum_eq_single_of_mem emptyW (Finset.mem_univ _)]
  · rw [Matrix.map_apply, (frame hs ht).triangular_inv emptyW emptyW le_rfl,
      ite_eq_left rfl, show (frame hs ht).deg emptyW = 0 from rfl, zpow_zero, mul_one]
    change D (along s t [false,b]) = _
    cases b
    · rw [along_aa hs ht]
      change (lp t - lp s) ^ 2 / 2 ∈ D.constField
      exact D.constField.div_mem
        (D.constField.pow_mem (D.constField.sub_mem (h.log t) (h.log s)) 2) (deriv_two D)
    · simp [along_ab hs ht, D.leibniz, h.log]
  · intro j _ hj
    rw [Matrix.map_apply, fixed_columns hs ht h b j hj, zero_mul]

end Li2Project.Rank
