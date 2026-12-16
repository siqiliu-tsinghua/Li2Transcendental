module

public import Li2Project.Algebra.Pair
public import OAI.NumberTheory.Transcendence.Shared.CDer
public import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
public import Mathlib.Analysis.Complex.IsIntegral

/-! Moving one value by a derivation that fixes the coefficients. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence IntermediateField

theorem transcendental_of_moved {x : ℂ} (D : CDer) (hx : D x ≠ 0) :
    Transcendental ℚ x :=
  fun ha => hx (FieldDerivation.deriv_zero_of_isAlgebraic D ha)

theorem transcendental_over_constants {x : ℂ} (D : CDer) (hx : D x ≠ 0) :
    Transcendental D.constField x :=
  fun ha => hx (FieldDerivation.deriv_zero_of_isAlgebraic
    (D.over (K := D.constField) fun a => a.property) ha)

theorem transcendental_adjoin_of_moved {s : Set ℂ} {x : ℂ} (D : CDer)
    (hs : ∀ y ∈ s, D y = 0) (hx : D x ≠ 0) :
    Transcendental (Algebra.adjoin qbar s) x := by
  rw [← IntermediateField.transcendental_adjoin_iff]
  exact fun ha => transcendental_over_constants D hx
    (ha.mono_base (adjoin_le_iff.mpr fun y hy => hs y hy))

theorem piPair_of_derivation {w : ℂ} (hp : Transcendental qbar piC)
    (D : CDer) (hπ : D piC = 0) (hw : D w ≠ 0) :
    AlgebraicIndependent qbar (piPair w) :=
  piPair_of_mem hp (F := D.constField) hπ (transcendental_over_constants D hw)

/-- The index types need not be finite. A direction for each new index suffices. -/
theorem independent_sum_of_derivations {ι κ : Type*} {x : ι → ℂ} {y : κ → ℂ}
    (hx : AlgebraicIndependent qbar x)
    (h : ∀ i, ∃ D : CDer, (∀ u, D (x u) = 0) ∧ D (y i) ≠ 0 ∧
      ∀ j, j ≠ i → D (y j) = 0) :
    AlgebraicIndependent qbar (Sum.elim x y) := by
  refine ai_sum_iff.mpr ⟨hx, CDer.algebraicIndependent_of_triangular (fun _ => (0 : ℕ)) ?_⟩
  intro i
  obtain ⟨D, hD, hi, hj⟩ := h i
  refine ⟨D, adjoin_le_iff.mpr ?_, hi, fun j hne _ => hj j hne⟩
  rintro _ ⟨u, rfl⟩
  exact hD u

theorem alg_star {z : ℂ} (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ (star z) :=
  hz.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom

theorem transcendental_star {z : ℂ} (h : Transcendental ℚ z) :
    Transcendental ℚ (star z) :=
  fun ha => h (by simpa using alg_star ha)

/-- Conjugation fixes ℚ and preserves the field of algebraic numbers setwise. -/
theorem piPair_star {w : ℂ} (h : AlgebraicIndependent qbar (piPair w)) :
    AlgebraicIndependent qbar (piPair (star w)) := by
  let σ := Complex.conjAe.restrictScalars ℚ
  have hq := h.restrictScalars (algebraMap ℚ qbar).injective
  have he : σ.toAlgHom ∘ piPair w = piPair (star w) := by
    funext i
    cases i with
    | none => exact Complex.conj_ofReal _
    | some => rfl
  rw [← he]
  exact (hq.map' (f := σ.toAlgHom) σ.injective).algebraicClosure

theorem piPair_upper_rat {q : ℚ} (h : AlgebraicIndependent qbar (piPair (li2 q))) :
    AlgebraicIndependent qbar (piPair (upper q)) := by
  simpa [upper] using piPair_star h

end Li2Project
