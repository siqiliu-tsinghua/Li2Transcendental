module

public import Li2Project.Statements
public import Li2Project.Bridge.OneField
import Li2Project.Conditional.Roots
import Li2Project.Algebra.Base
import Li2Project.Bridge.PeriodValues

/-! Extension of T2 to all nonreal roots of unity, via the period
velocity at weight two. The base can be the full one-motive field. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence MixedTate

variable {z : ℂ}

theorem root_mem_qbar (hf : IsOfFinOrder z) : z ∈ qbar := by
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hn (by rw [e]; exact isAlgebraic_one))

theorem root_transcendental (hf : IsOfFinOrder z) (h1 : z ≠ 1) (hm : z ≠ -1) :
    Transcendental F1 (li2 z) :=
  root_transcendental_of_polylog Bridge.polylogVelocity (root_mem_qbar hf) hf h1 hm

theorem pi_li2_root (hf : IsOfFinOrder z) (h1 : z ≠ 1) (hm : z ≠ -1) :
    AlgebraicIndependent qbar (piPair (li2 z)) ∧
      AlgebraicIndependent qbar (piPair (upper z)) := by
  have ho : OffCut z := fun e => False.elim (root_im_ne_zero hf h1 hm e)
  rw [upper_off_cut ho, and_self]
  exact piPair_of_mem piC_transcendental piC_mem_F1 (root_transcendental hf h1 hm)

end Li2Project
