module

public import Li2Project.Dilog.LipFamily
public import Li2Project.Arithmetic.Symmetries
import Li2Project.Algebra.Base

/-! A simultaneous two-sided criterion. Over a field between the
algebraic numbers with π and the zeta constants, rational arguments
on the cut must be multiplicatively independent and have independent
symbols. Both conditions are also sufficient. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence MixedTate IntermediateField Complex Set

variable {ι : Type*} {F : IntermediateField qbar ℂ}

def ratLips (q : ι → ℚ) (i : ι × Bool) := ratValue i.2 (q i.1)

theorem ratLips_iff (q : ι → ℚ) (hπ : piC ∈ F) (hle : F ≤ zetaConstants) :
    AlgebraicIndependent F (ratLips q) ↔
      (∀ i, 1 < q i) ∧ MultiplicativelyIndependent (fun i => (q i : ℂ)) ∧
      LinearIndependent ℚ (liSymbol ∘ q) := by
  let x (i : ι) : ℝ := q i
  have he : ratLips q = lips x := by
    funext i
    simp [ratLips,lips,x,ratValue,branchValue]
  have ha (i : ι) : (x i : ℂ) ∈ qbar := by
    simpa only [x, ofReal_ratCast] using (show (q i : ℂ) ∈ qbar from qbar.algebraMap_mem (q i))
  have hg := logs_iff_multiplicative ha hπ hle
  have e : (fun i => (x i : ℂ)) = fun i => (q i : ℂ) := by simp [x]
  rw [e] at hg
  rw [he]
  constructor
  · intro h
    have hx (i) : 1 < x i := by
      by_contra! hn
      have hh : upper (x i) = li2 (x i) := by
        rcases hn.eq_or_lt with hi | hi
        · simp [hi,upper,piC]
        · exact upper_off_cut (by intro _; exact hi)
      have u := h.injective (show lips x (i,true) = lips x (i,false) from hh)
      exact (by decide : true ≠ false) (congrArg Prod.snd u)
    have hm := multiplicative_of_logs hπ (logs_of_lips hx hπ h)
    rw [e] at hm
    refine ⟨fun i => by exact_mod_cast (show 1 < (q i : ℝ) from hx i),hm,?_⟩
    have h1 := (zeta_symbol_family q (fun _ => false)).necessary logs_le_F1
    apply h1
    simpa only [ratValue,Bool.false_eq_true,ite_false,x,ofReal_ratCast] using
      lower_of_lips hx hπ degree_two_projection ha h
  · rintro ⟨hq,hm,hs⟩
    have hx (i) : 1 < x i := by
      change 1 < (q i : ℝ)
      exact_mod_cast hq i
    apply lips_of_lower hx hπ (hle.trans zetaConstants_le)
      (fun i => F1_le_cyclotomic.trans cyclotomic_le_zeta (algebraic_log_mem_F1 (ha i)))
    · simpa only [x,ofReal_ratCast] using hg.mpr hm
    · simpa only [ratValue,Bool.false_eq_true,ite_false,x,ofReal_ratCast] using
        (zeta_independent_iff q (fun _ => false)).mpr hs

theorem pi_ratLips_iff (q : ι → ℚ) :
    AlgebraicIndependent qbar (Sum.elim (fun _ : Unit => piC) (ratLips q)) ↔
      (∀ i, 1 < q i) ∧ MultiplicativelyIndependent (fun i => (q i : ℂ)) ∧
      LinearIndependent ℚ (liSymbol ∘ q) := by
  have hp : AlgebraicIndependent qbar (fun _ : Unit => piC) :=
    algebraicIndependent_unique_type_iff.mpr piC_transcendental
  rw [ai_sum_iff, and_iff_right hp, range_unique]
  exact ratLips_iff q (subset_adjoin _ _ (mem_singleton _)) piField_le_zetaConstants

theorem rat_lips_singleton_iff (q : ℚ) (hπ : piC ∈ F) (hle : F ≤ zetaConstants) :
    AlgebraicIndependent F (fun b => ratValue b q) ↔ 1 < q ∧ q ≠ 2 := by
  let σ : Bool ≃ Unit × Bool :=
    ⟨fun b => ((),b),Prod.snd,fun _ => rfl,by rintro ⟨⟨⟩,_⟩; rfl⟩
  have e : AlgebraicIndependent F (fun b => ratValue b q) ↔
      AlgebraicIndependent F (ratLips (fun _ : Unit => q)) :=
    algebraicIndependent_equiv (R := ↥F) (f := ratLips (fun _ : Unit => q)) σ
  rw [e,ratLips_iff _ hπ hle,linearIndependent_unique_iff]
  simp only [Function.comp_apply,ne_eq,liSymbol_eq_zero_iff]
  constructor
  · rintro ⟨h,_,hs⟩
    exact ⟨h (),fun he => hs (.inr (.inr (.inr (.inr he))))⟩
  · rintro ⟨h,h2⟩
    refine ⟨fun _ => h,multiplicativelyIndependent_singleton
      (by exact_mod_cast (zero_lt_one.trans h).ne') ?_,?_⟩
    · intro hf
      have hn := hf.norm_eq_one
      have hp : 0 < (q : ℝ) := by exact_mod_cast zero_lt_one.trans h
      rw [← ofReal_ratCast, norm_real, Real.norm_eq_abs, abs_of_pos hp] at hn
      exact h.ne' (by exact_mod_cast hn)
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> norm_num at *

end Li2Project
