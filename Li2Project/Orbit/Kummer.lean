module

public import Li2Project.Orbit.Comparison

/-! Weight and weight-minus-two projections on the two-dimensional Kummer blocks. -/

public noncomputable section

namespace Li2Project.Period
open OAI.NumberTheory.Transcendence
open MixedTate Groups Matrix

variable {D E : CDer} {z : ℂ}

theorem weight_kummer (h : (kummer z).velocity D = (kummer z).wtInf id) :
    D z = -2 * z := by
  have he := weight_on_betti (TMatrix.step 0 z) D h ((TMatrix.step 0 z).col_mem_bet 1) 0
  simpa [TMatrix.step_P, TMatrix.step_deg] using he

theorem kummer_entries (D : CDer) (z : ℂ) :
    (kummer z).velocityR D 0 0 * tatePeriod = D tatePeriod ∧
    (kummer z).velocityR D 0 0 * z + (kummer z).velocityR D 0 1 = D z := by
  have h (j : Fin 2) := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 j)
    ((kummer z).velocityR_mul_P D)
  constructor
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, kummer_P] using h 0
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, kummer_P] using h 1

theorem project_kummer (h : (kummer z).VelocityPart id (-2) D E)
    (hD : D piC = 0) : E tatePeriod = 0 ∧ E z = D z := by
  have h00 : (kummer z).velocityR E 0 0 = 0 := by
    rw [kummer, TMatrix.velocity_part (p := TMatrix.step 0 z) h]
    simp
  have h01 : (kummer z).velocityR E 0 1 = (kummer z).velocityR D 0 1 := by
    rw [kummer, TMatrix.velocity_part (p := TMatrix.step 0 z) h]
    simp [TMatrix.step_deg]
  have hD0 := (mul_eq_zero.mp ((kummer_entries D z).1.trans (deriv_tate hD))).resolve_right
    tatePeriod_ne_zero
  rw [← (kummer_entries E z).1, ← (kummer_entries E z).2, ← (kummer_entries D z).2,
    h00, hD0, h01, zero_mul, zero_mul]
  exact ⟨rfl, rfl⟩

theorem deriv_pi_of_tate (h : E tatePeriod = 0) : E piC = 0 := by
  change E (2 * piC * Complex.I) = 0 at h
  simpa [E.leibniz, deriv_two, deriv_I, Complex.I_ne_zero] using h

theorem project_direction {p : Nat.Primes} (hd : PrimeDirection p D)
    (h : ∀ r, (kummer (base (some r))).VelocityPart id (-2) D E) :
    PrimeDirection p E :=
  ⟨deriv_pi_of_tate (project_kummer (h p) hd.1).1,
   fun r => (project_kummer (h r) hd.1).2.trans (hd.2 r)⟩

end Li2Project.Period
