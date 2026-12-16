module

public import Li2Project.Orbit.Columns

/-!
Transport the second inertia generator along an arbitrary traverse to the second pole.
The logarithm occurring in this column need not be a rational multiple of the Tate period.
-/

@[expose] public noncomputable section

namespace Li2Project.Period
open OAI.NumberTheory.Transcendence
open Curves MixedTate
open Curves.Series Curves.Tangent

abbrev origin : Endpoint ℂ := (0, 1)
abbrev finish : Endpoint ℂ := (1, -1)
abbrev second (ξ : ℂˣ) : Endpoint ℂ := ((ξ : ℂ)⁻¹, 1)

theorem two_letters (U V : Words ℂ Bool) (i j : Bool) :
    (U * V) [i,j] = aug U * V [i,j] + U [i] * V [j] + U [i,j] * aug V := by
  rw [Series.mul_apply _ _ (by trivial), sum_splits_cons, sum_splits_cons]
  simp [aug_apply, add_assoc]

/-- The de Rham coefficients of a transported positive loop at the true pole. -/
def transport (U V : Words ℂ Bool) : Words ℂ Bool :=
  tatePeriod • ((U * antipode V) * (X true * V))

theorem transport_letter {U V : Words ℂ Bool} (hu : aug U = 1) (hv : aug V = 1)
    (b : Bool) :
    transport U V [b] = if b then tatePeriod else 0 := by
  cases b <;> simp [transport, mul_singleton, hu, hv, X_apply]

theorem transport_two {U V : Words ℂ Bool} (hu : aug U = 1) (hv : aug V = 1)
    (h0 : U [false] = 0) :
    transport U V [false,true] = tatePeriod * (-V [false]) := by
  rw [transport, Series.smul_apply, two_letters,
    X_mul_apply_cons _ _ _ (by trivial)]
  simp [mul_singleton, hu, hv, h0, X_apply]

variable {ξ : ℂˣ} {U V : Words ℂ Bool}

theorem transport_mem (hU : IsTraverse (liPole ξ) origin finish U)
    (hV : IsTraverse (liPole ξ) origin (second ξ) V) (n : ℕ) :
    trunc (Bound.le_top _) (transport U V) ∈ PathRat (liPole ξ) origin finish n := by
  rw [transport, map_smul, map_mul, map_mul _ (X true) V, trunc_X, ← mul_smul_comm, ← smul_mul_assoc]
  exact PathRat.mul_mem ((hU.mul hV.antipode).mem n)
    (PathRat.mul_mem (PathRat.inertia_mem _ _ n true rfl) (hV.mem n))

theorem exp_second (hV : IsTraverse (liPole ξ) origin (second ξ) V) :
    Complex.exp (-V [false]) = (ξ : ℂ) := by
  rw [Complex.exp_neg, hV.exp_single]
  simp [Endpoint.gap]

theorem exp_finish (hU : IsTraverse (liPole ξ) origin finish U) (h : (ξ : ℂ) ≠ 1) :
    Complex.exp (U [true]) = 1 - (ξ : ℂ) := by
  rw [hU.exp_single, liPole_true, Endpoint.gap_ne _ (show finish.1 ≠ (ξ : ℂ)⁻¹ by
    simpa [finish, eq_comm] using h), Endpoint.gap_ne _ (show origin.1 ≠ (ξ : ℂ)⁻¹ by
    simp [ξ.ne_zero.symm])]
  change (1 - (ξ : ℂ)⁻¹) / (0 - (ξ : ℂ)⁻¹) = _
  field_simp
  ring

variable [FreeLine] {D E : CDer}

/-- A pure length-one velocity acts on row 01 by the logarithmic displacement
of the second pole. There is no unknown length-two contribution. -/
theorem adjacent_velocity (hξ : Clear (liPole ξ))
    (h : (block ξ).toSys.VelocityPart id (-2) D E) (hπ : E piC = 0) :
    (block ξ).toSys.velocityR E ab (oneWord true) = E (Complex.log ξ) := by
  obtain ⟨V, hV⟩ := IsTraverse.exists_traverse (liPole ξ) origin (second ξ)
  have hU := traverse_straight hξ
  have h0 := straight_letter hξ false (.inl rfl)
  have he := derivative_series h (transport_mem hU hV 2)
    (transport_letter hU.aug hV.aug false)
  rw [transport_two hU.aug hV.aug h0, transport_letter hU.aug hV.aug true,
    E.leibniz, deriv_tate hπ, smul_zero, add_zero, smul_eq_mul,
    deriv_eq_of_exp_eq hπ ((exp_second hV).trans (Complex.exp_log ξ.ne_zero).symm)] at he
  apply mul_right_cancel₀ tatePeriod_ne_zero
  exact he.symm.trans (mul_comm _ _)

theorem derivative_pathLi (hξ : Clear (liPole ξ))
    (h : (block ξ).toSys.VelocityPart id (-2) D E) (hπ : E piC = 0) :
    E (pathLi 1 ξ) = E (Complex.log ξ) * (-straight (liPole ξ) [true]) := by
  have hU := traverse_straight hξ
  have h0 := straight_letter hξ false (.inl rfl)
  have he := derivative_series h (hU.mem 2) h0
  rw [adjacent_velocity hξ h hπ] at he
  change E (-straight (liPole ξ) [false, true]) = _
  rw [map_neg, he, mul_neg]

end Li2Project.Period
