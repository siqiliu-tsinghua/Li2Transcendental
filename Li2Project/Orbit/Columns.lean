module

public import Li2Project.Orbit.PrimeAction
public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Velocity
public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Li

/-!
The upstream comparison goes from Betti to de Rham. Each rational Betti
vector, expressed in de Rham coordinates, satisfies the same velocity equation.
-/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence
open Groups Curves MixedTate Matrix
open Curves.Series Curves.Tangent

theorem deriv_betti {ι : Type} [Fintype ι] [DecidableEq ι] (P : TMatrix ι)
    (D : CDer) {v : ι → ℂ} (hv : v ∈ P.bet) :
    D ∘ v = P.toSys.velocityR D *ᵥ v := by
  obtain ⟨c, rfl⟩ := (P.mem_bet_iff_mulVec _).mp hv
  rw [mulVec_mulVec, ← P.toSys_P, RSys.velocityR_mul_P]
  funext i
  simp only [Function.comp_apply, mulVec, dotProduct, map_sum, Matrix.map_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz : D (c j : ℂ) = 0 := D.map_algebraMap (c j)
  rw [D.leibniz, hz, smul_zero, zero_add, smul_eq_mul, mul_comm]

theorem weight_on_betti {ι : Type} [Fintype ι] [DecidableEq ι] (P : TMatrix ι)
    (D : CDer) (hD : P.toSys.velocity D = P.toSys.wtInf id)
    {v : ι → ℂ} (hv : v ∈ P.bet) (i : ι) :
    D (v i) = ((-2 * P.deg i : ℤ) : ℂ) * v i := by
  have e := congrFun (deriv_betti P D hv) i
  rw [← RSys.dR_velocity, hD] at e
  change D (v i) = (P.dR P (P.toSys.wtInf id) *ᵥ v) i at e
  rwa [P.wtInf_dR, mulVec_diagonal] at e

namespace Period

abbrev W := Word Bool 2

def oneWord (b : Bool) : W := ⟨[b], by simp⟩
def ab : W := ⟨[false, true], by decide⟩

def block (ξ : ℂˣ) := liMatrix ξ 2

/-- The only possible nonzero columns in row 01 are the two length-one words.
If the false letter vanishes, just the true letter remains. -/
theorem derivative_row {ξ : ℂˣ} {D E : CDer}
    (h : (block ξ).toSys.VelocityPart id (-2) D E)
    {v : W → ℂ} (hv : v ∈ (block ξ).bet) (h0 : v (oneWord false) = 0) :
    E (v ab) = (block ξ).toSys.velocityR E ab (oneWord true) * v (oneWord true) := by
  have he := congrFun (deriv_betti _ E hv) ab
  rw [Function.comp_apply] at he
  rw [he, mulVec, dotProduct, Finset.sum_eq_single (oneWord true)]
  · intro j _ hj
    by_cases hlen : j.val.length = 1
    · have : j = oneWord false := by
        obtain ⟨l, hl⟩ := j
        obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen
        cases b
        · rfl
        · exact (hj rfl).elim
      rw [this, h0, mul_zero]
    · rw [TMatrix.velocity_part h, ite_eq_right, zero_mul]
      change ¬ -2 * (2 - (j.val.length : ℤ)) = -2
      omega
  · simp

variable [FreeLine] {ξ : ℂˣ}

/-- Apply the row computation to any rational truncated series. -/
theorem derivative_series {D E : CDer}
    (h : (block ξ).toSys.VelocityPart id (-2) D E) {V : Words ℂ Bool}
    (hv : trunc (Bound.le_top _) V ∈ PathRat (liPole ξ) (0,1) (1,-1) 2)
    (h0 : V [false] = 0) :
    E (V [false,true]) =
      (block ξ).toSys.velocityR E ab (oneWord true) * V [true] := by
  have hmem := (pathMatrix_mem_bet _ _ _ _).mpr hv
  have h0' : (trunc (Bound.le_top (.fin 2)) V).coeff (oneWord false) = 0 := by
    simpa [oneWord] using h0
  simpa [ab, oneWord] using derivative_row h hmem h0'

theorem weight_pathLi (hξ : Clear (liPole ξ)) {D : CDer}
    (hD : (block ξ).toSys.velocity D = (block ξ).toSys.wtInf id) :
    D (pathLi 1 ξ) = -4 * pathLi 1 ξ := by
  have hmem := (pathMatrix_mem_bet _ _ _ _).mpr
    ((traverse_straight hξ).mem 2)
  have he := weight_on_betti (block ξ) D hD hmem ab
  norm_num [block, liMatrix, ab] at he
  simp [pathLi, he]

end Period
end Li2Project
