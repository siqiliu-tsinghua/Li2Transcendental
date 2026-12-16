module

import Li2Project.Dilog.MixedFamily
import Li2Project.Catalan.Value

open Li2Project OAI.NumberTheory.Transcendence MixedTate Hoffman

#check @zeta_trdeg
#check @zetaAndL_with_symbols_iff
#check @zetaAndL_with_base
#check @zetaAndL_with_logOrDilog

example : AlgebraicIndependent F1
    (Sum.elim (fun b : Bool => if b then (catalan : ℂ) else riemannZeta 3)
      (fun s : OddPrime => li2 (s.val.val : ℂ)⁻¹)) := by
  let f : Bool → (ℕ ⊕ Multi) ⊕ DLIndex.Nontriv
    | false => .inl (.inl 0)
    | true => .inr DLIndex.catalan
  have hi : Function.Injective (Sum.map f (id : OddPrime → OddPrime)) := by
    rintro ((_ | _) | s) ((_ | _) | t) h <;> simp_all [f]
  convert zetaAndL_reciprocals.comp _ hi using 1
  funext i
  rcases i with (_ | _) | s
  · simp [f,zetaAndL,genS]
  · exact catalan_L_value.symm
  · rfl

example : Transcendental zetaConstants (upper 2) := by
  have ha : IsAlgebraic ℚ (2 : ℂ) := by simpa using isAlgebraic_ratCast ℚ 2
  apply (transcendental_over_zetaConstants_iff ha true).mpr
  refine ⟨by norm_num,fun hf => ?_⟩
  have e := hf.norm_eq_one
  norm_num at e

example : li2 Complex.I ∈ zetaConstants := by
  apply root_mem_zetaConstants (b := false)
  apply isOfFinOrder_iff_pow_eq_one.mpr
  exact ⟨4,by decide,by rw [show 4 = 2 * 2 by rfl,pow_mul,Complex.I_sq]; norm_num⟩

example {s : List ℕ} (hs : Admissible s) : (mzv s : ℂ) ∈ zetaConstants :=
  (show mzvField ≤ zetaConstants from le_sup_left) (mzv_mem_field hs)

#print axioms Li2Project.zeta_direction
#print axioms Li2Project.zeta_trdeg
#print axioms Li2Project.zeta_reciprocals
#print axioms Li2Project.zetaAndL_reciprocals
#print axioms Li2Project.zetaAndL_with_symbols_iff
#print axioms Li2Project.zetaAndL_with_base
#print axioms Li2Project.zetaAndL_with_logOrDilog
#print axioms Li2Project.transcendental_over_zetaConstants_iff
