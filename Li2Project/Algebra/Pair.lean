module

public import Li2Project.Statements
public import OAI.NumberTheory.Transcendence.Fields.Option

public noncomputable section

namespace Li2Project
open IntermediateField
local notation "k" => algebraicClosure ℚ ℂ

/-- Put π first in the statement, but adjoin it before testing the other entry. -/
theorem piPair_iff (w : ℂ) :
    AlgebraicIndependent k (piPair w) ↔
      Transcendental k piC ∧ Transcendental (adjoin k {piC}) w := by
  classical
  let e := Equiv.swap (none : Option Unit) (some ())
  have he : piPair w ∘ e = fun i : Option Unit => i.elim w (fun _ => piC) := by
    funext i
    rcases i with _ | ⟨⟨⟩⟩ <;> simp [e, piPair]
  rw [← algebraicIndependent_equiv e, he, ai_option_iff,
    algebraicIndependent_singleton_iff (), Set.range_unique]

theorem piPair_of_mem {F : IntermediateField k ℂ} {w : ℂ}
    (hp : Transcendental k piC) (hm : piC ∈ F) (hw : Transcendental F w) :
    AlgebraicIndependent k (piPair w) :=
  (piPair_iff _).mpr ⟨hp, fun ha =>
    hw (ha.mono_base (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hm)))⟩

theorem transcendental_real_of_complex {r : ℝ} (h : Transcendental k (r : ℂ)) :
    Transcendental ℚ r :=
  (transcendental_algebraMap_iff (A := ℂ) (algebraMap ℝ ℂ).injective).mp
    (h.restrictScalars (algebraMap ℚ k).injective)

end Li2Project
