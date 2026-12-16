module

public import Li2Project.Orbit.DegreeTwo
public import Li2Project.Analysis.Series
public import OAI.NumberTheory.Transcendence.MixedTate.MZVPaths
public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Li

/-! The weight −4 projection kills every cyclotomic polylogarithm
of order greater than two. At order two the power series gives the
same value as our integral, including the endpoint 1. -/

public noncomputable section

namespace Li2Project.Period
open OAI.NumberTheory.Transcendence Curves MixedTate Groups MumfordTate Matrix

variable {D E : CDer} {z : ℂ} {d : ℕ} {ξ : ℂˣ}

theorem step_zero_of_shift_ne {w : ℤ} (h : (TMatrix.step d z).toSys.VelocityPart id w D E)
    (hw : w ≠ 0) (hd : -2 * ((d : ℤ) + 1) ≠ w) : E z = 0 := by
  change (TMatrix.step d z).toSys.P.val.map E 0 1 = 0
  rw [← RSys.velocityR_mul_P, Matrix.mul_apply, Fin.sum_univ_two,
    TMatrix.velocity_part h, TMatrix.velocity_part h]
  split_ifs <;> simp only [TMatrix.step_deg, cons_val_zero, cons_val_one, zero_mul, add_zero] at *
    <;> omega

theorem step_zero_of_degree_ne (h : (TMatrix.step d z).toSys.VelocityPart id (-4) D E)
    (hd : d ≠ 1) : E z = 0 :=
  step_zero_of_shift_ne h (by decide) (by omega)

theorem log_root_pathLi_zero [FreeLine] (hp : PathConjugates)
    (he : WeightVelocity HGeometric (-2) D E) (ha : (ξ : ℂ) ∈ qbar)
    (hf : IsOfFinOrder ξ) (d : ℕ) : E (pathLi (d+1) ξ) = 0 :=
  step_zero_of_shift_ne (he (Paths.pathLi_match hp (σ := 1) (η := ξ) rfl ha hf _).fst)
    (by decide) (by omega)

theorem root_pathLi_zero [FreeLine] (hp : PathConjugates)
    (he : WeightVelocity HGeometric (-4) D E) (ha : (ξ : ℂ) ∈ qbar)
    (hf : IsOfFinOrder ξ) (hd : d ≠ 1) : E (pathLi d ξ) = 0 :=
  step_zero_of_degree_ne (he (Paths.pathLi_match hp (σ := 1) (η := ξ) rfl ha hf d).fst) hd

theorem root_val_order (hf : IsOfFinOrder ξ) : IsOfFinOrder (ξ : ℂ) := by
  obtain ⟨n,hp,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hp,by rw [← Units.val_pow_eq_pow_val, e, Units.val_one]⟩

theorem root_pathLi_two (hf : IsOfFinOrder ξ) : pathLi 1 ξ = li2 ξ := by
  have h := (root_val_order hf).norm_eq_one.le
  exact (hasSum_pathLi h 1 (by decide)).unique (li2_hasSum_zeroBased h)

end Li2Project.Period
