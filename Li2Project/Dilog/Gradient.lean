module

public import Li2Project.Rank.Gradient
public import Li2Project.Dilog.ZetaField
import Li2Project.Orbit.Derivations

/-! Rank without adjoining prime logarithms. The same two blocks compute
the rank relative to π and over the larger field of zeta constants. A
third row suffices for the absolute rank. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence IntermediateField Set

theorem piField_le_zetaConstants : piField ≤ zetaConstants :=
  adjoin_le_iff.mpr (singleton_subset_iff.mpr pi_mem_zetaConstants)

variable {ι : Type*} (q : ι → ℚ) (b : ι → Bool)

theorem gradient_family :
    LinearFamily ℂ (fun i => ratValue (b i) (q i)) (fun i => gradient (b i) (q i))
      piField zetaConstants := by
  apply Rank.gradient_of_symbols (zeta_symbol_family q b) _ zetaConstants_le
  intro p
  obtain ⟨D,h,_,e⟩ := zeta_prime_velocity p
  exact ⟨D,h.toAction,e⟩

theorem absolute_gradient_family :
    LinearFamily ℂ (fun i => ratValue (b i) (q i)) (fun i => absoluteGradient (b i) (q i))
      ⊥ ⊥ := by
  obtain ⟨W,h⟩ := weight_realization
  exact Rank.absoluteGradient_of_weight (gradient_family q b) h

theorem pi_with_ratValues_iff :
    AlgebraicIndependent qbar (Sum.elim (fun _ : Unit => piC) fun i => ratValue (b i) (q i)) ↔
      LinearIndependent ℂ (fun i => gradient (b i) (q i)) := by
  have h : AlgebraicIndependent qbar (fun _ : Unit => piC) :=
    algebraicIndependent_unique_type_iff.mpr piC_transcendental
  rw [ai_sum_iff, and_iff_right h, range_unique]
  exact (gradient_family q b).independent_iff le_rfl piField_le_zetaConstants

theorem absolute_independent_iff :
    AlgebraicIndependent qbar (fun i => ratValue (b i) (q i)) ↔
      LinearIndependent ℂ (fun i => absoluteGradient (b i) (q i)) :=
  (absolute_gradient_family q b).absolute_independent_iff

theorem absolute_ratValues_trdeg :
    Algebra.trdeg qbar (adjoin qbar (range fun i => ratValue (b i) (q i))) =
      Module.rank ℂ (Submodule.span ℂ (range fun i => absoluteGradient (b i) (q i))) :=
  (absolute_gradient_family q b).absolute_trdeg

variable {F : IntermediateField qbar ℂ} (hlo : piField ≤ F) (hhi : F ≤ zetaConstants)

include hlo hhi

theorem gradient_trdeg :
    Algebra.trdeg F (adjoin F (range fun i => ratValue (b i) (q i))) =
      Module.rank ℂ (Submodule.span ℂ (range fun i => gradient (b i) (q i))) :=
  (gradient_family q b).trdeg_eq hlo hhi

theorem gradient_independent_iff :
    AlgebraicIndependent F (fun i => ratValue (b i) (q i)) ↔
      LinearIndependent ℂ (fun i => gradient (b i) (q i)) :=
  (gradient_family q b).independent_iff hlo hhi

theorem gradient_algebraic_iff (s : Set ι) (i : ι) :
    IsAlgebraic (adjoin F ((fun j => ratValue (b j) (q j)) '' s)) (ratValue (b i) (q i)) ↔
      gradient (b i) (q i) ∈ Submodule.span ℂ ((fun j => gradient (b j) (q j)) '' s) :=
  (gradient_family q b).algebraic_iff hlo hhi s i

end Li2Project
