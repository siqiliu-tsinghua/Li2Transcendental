module

public import Li2Project.Orbit.Kummer

/-! On a word of length two the two negative weight projections
add back to the original derivation, provided it kills the Tate period. -/

public noncomputable section

namespace Li2Project.Period
open OAI.NumberTheory.Transcendence MixedTate Groups Curves Matrix
open Curves.Tangent

variable {D E F : CDer}

theorem velocity_zero_ge {n : Type} [DecidableEq n] [Fintype n] (p : TMatrix n)
    (hπ : D piC = 0) (i j : n) (h : p.deg i ≤ p.deg j) : p.toSys.velocityR D i j = 0 := by
  rw [RSys.velocityR_eq, TMatrix.toSys_P, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge (p.deg k) (p.deg j) with hk | hk
  · have hn : k ≠ j := fun e => hk.ne (congrArg p.deg e)
    rw [p.triangular_inv k j hk.le, ite_eq_right hn, mul_zero]
  rw [Matrix.map_apply, p.triangular i k (h.trans hk)]
  split
  · rw [show D (tatePeriod ^ p.deg i) = 0 from
      zpow_mem (show tatePeriod ∈ D.constField from deriv_tate hπ) _, zero_mul]
  · rw [map_zero, zero_mul]

variable {ξ : ℂˣ}

theorem velocity_ab_add (hπ : D piC = 0)
    (h2 : (block ξ).toSys.VelocityPart id (-2) D E)
    (h4 : (block ξ).toSys.VelocityPart id (-4) D F) (j : W) :
    (block ξ).toSys.velocityR D ab j =
      (block ξ).toSys.velocityR E ab j + (block ξ).toSys.velocityR F ab j := by
  rw [TMatrix.velocity_part h2, TMatrix.velocity_part h4]
  have he : (block ξ).deg ab = 2 := rfl
  have hj : 0 ≤ (block ξ).deg j := Int.natCast_nonneg j.val.length
  split_ifs <;> try omega
  · rw [add_zero]
  · rw [zero_add]
  · rw [velocity_zero_ge _ hπ _ _ (by omega), add_zero]

theorem velocity_ab_deriv (hπ : D piC = 0)
    (h2 : (block ξ).toSys.VelocityPart id (-2) D E)
    (h4 : (block ξ).toSys.VelocityPart id (-4) D F)
    {v : W → ℂ} (hv : v ∈ (block ξ).bet) : D (v ab) = E (v ab) + F (v ab) := by
  change (D ∘ v) ab = (E ∘ v) ab + (F ∘ v) ab
  rw [deriv_betti _ D hv, deriv_betti _ E hv, deriv_betti _ F hv]
  simp only [mulVec, dotProduct, velocity_ab_add hπ h2 h4, add_mul, Finset.sum_add_distrib]

theorem derivative_degree_two [FreeLine] (hz : OffCut ξ) (hπ : D piC = 0)
    (h2 : (block ξ).toSys.VelocityPart id (-2) D E)
    (h4 : (block ξ).toSys.VelocityPart id (-4) D F)
    (he : E piC = 0) (hl : E (Complex.log ξ) = 0) :
    F (li2 ξ) = D (li2 ξ) := by
  have hv := (pathMatrix_mem_bet _ _ _ _).mpr
    ((traverse_straight (clear_of_offCut hz)).mem 2)
  have ha := velocity_ab_deriv hπ h2 h4 hv
  have e : D (pathLi 1 ξ) = E (pathLi 1 ξ) + F (pathLi 1 ξ) := by
    simp [pathLi, ab] at ha ⊢
    rw [ha, neg_add]
  rw [li2_eq_pathLi hz, e, derivative_pathLi (clear_of_offCut hz) h2 he, hl,
    zero_mul, zero_add]

end Li2Project.Period
