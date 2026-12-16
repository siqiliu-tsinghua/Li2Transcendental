module

public import Li2Project.Dilog.SymbolZero
public import Li2Project.Rank.Degree
import Li2Project.Orbit.Derivations
import Li2Project.Rank.Factor

/-! The exact symbol criterion, for arbitrary indexed families of rational
arguments, and for finite rational linear combinations of their values.
The base contains π and all prime logarithms and may also contain G. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence IntermediateField Set

local notation "k" => algebraicClosure ℚ ℂ

theorem logField_le_pairLogsField : logField ≤ pairLogsField := logField_le_pair

variable {ι κ : Type*} (q : ι → ℚ) (above : ι → Bool)

theorem rational_symbol_family :
    SymbolFamily (fun i => ratValue (above i) (q i)) (liSymbol ∘ q) := by
  apply SymbolFamily.of_coordinates
  · intro D h
    obtain ⟨L,e⟩ := Rank.rational_functional h
    exact ⟨L, fun i => e (above i) (q i)⟩
  · rintro ⟨p,r⟩
    obtain ⟨D,hd⟩ := prime_velocity p
    obtain ⟨E,he⟩ := prime_velocity r
    have h := adjoin_le_iff.mpr (range_subset_iff.mpr
      (show ∀ j, pairLogs j ∈ (⁅D,E⁆ : CDer).constField from hd.commutator_pairLogs he))
    exact ⟨⁅D,E⁆, h, fun i =>
      hd.toAction.symbol he.toAction (above i) (q i)⟩

theorem independent_iff_symbols :
    AlgebraicIndependent k (Sum.elim pairLogs fun i => ratValue (above i) (q i)) ↔
      LinearIndependent ℚ (liSymbol ∘ q) := by
  rw [ai_sum_iff, and_iff_right pairLogs_independent]
  exact (rational_symbol_family q above).independent_iff logField_le_pairLogsField le_rfl

theorem independent_base_iff_symbols :
    AlgebraicIndependent k (Sum.elim base fun i => ratValue (above i) (q i)) ↔
      LinearIndependent ℚ (liSymbol ∘ q) := by
  rw [ai_sum_iff, and_iff_right base_independent]
  exact (rational_symbol_family q above).independent_iff le_rfl logField_le_pairLogsField

theorem independent_combinations_iff_symbols (a : κ → ι →₀ ℚ) :
    AlgebraicIndependent k (Sum.elim pairLogs fun j =>
      Finsupp.linearCombination ℚ (fun i => ratValue (above i) (q i)) (a j)) ↔
    LinearIndependent ℚ (fun j => Finsupp.linearCombination ℚ (liSymbol ∘ q) (a j)) := by
  rw [ai_sum_iff, and_iff_right pairLogs_independent]
  exact ((rational_symbol_family q above).combinations a).independent_iff
    logField_le_pairLogsField le_rfl

variable {F : IntermediateField k ℂ} (hlo : logField ≤ F) (hhi : F ≤ pairLogsField)

include hlo hhi

/-- A prescribed subfamily generates the value up to algebraicity
exactly when the corresponding symbols linearly span its symbol. -/
theorem algebraic_iff_symbol_span (s : Set ι) (i : ι) :
    IsAlgebraic (adjoin F ((fun j => ratValue (above j) (q j)) '' s))
      (ratValue (above i) (q i)) ↔
    liSymbol (q i) ∈ Submodule.span ℚ ((liSymbol ∘ q) '' s) :=
  (rational_symbol_family q above).algebraic_iff hlo hhi s i

theorem rational_trdeg :
    Algebra.trdeg F (adjoin F (range fun i => ratValue (above i) (q i))) =
      Module.rank ℚ (Submodule.span ℚ (range (liSymbol ∘ q))) :=
  (rational_symbol_family q above).trdeg_eq hlo hhi

theorem rational_trdeg_finite [Finite ι] :
    Algebra.trdeg F (adjoin F (range fun i => ratValue (above i) (q i))) =
      (symbolRank q : Cardinal) :=
  (rational_symbol_family q above).trdeg_eq_finrank hlo hhi

theorem combinations_trdeg (a : κ → ι →₀ ℚ) :
    Algebra.trdeg F (adjoin F (range fun j =>
      Finsupp.linearCombination ℚ (fun i => ratValue (above i) (q i)) (a j))) =
      Module.rank ℚ (Submodule.span ℚ
        (range fun j => Finsupp.linearCombination ℚ (liSymbol ∘ q) (a j))) :=
  ((rational_symbol_family q above).combinations a).trdeg_eq hlo hhi

end Li2Project
