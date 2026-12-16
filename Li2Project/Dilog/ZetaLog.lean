module

public import Li2Project.Dilog.ZetaField
public import Li2Project.Dilog.Multiplicative

/-! The logarithmic directions give independence over π, multiple
zeta values and cyclotomic polylogarithms. In this field precisely
zero and the roots of unity are the exceptional algebraic arguments. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence MixedTate Curves Period Complex

variable {ι : Type*} {z : ι → ℂ}

theorem independent_over_zetaConstants (hz : ∀ i, IsAlgebraic ℚ (z i))
    (hm : MultiplicativelyIndependent z) (kind : ι → Option Bool) :
    AlgebraicIndependent zetaConstants (fun i => logOrDilog (kind i) (z i)) := by
  have ha : ∀ i, z i ∈ qbar := fun i => mem_algebraicClosure_iff.mpr (hz i)
  have hl := (logList_independent_iff z).mpr hm
  have h := independent_logList ha hl
  refine CDer.algebraicIndependent fun y => ?_
  obtain ⟨D,hd,e⟩ := prescribe_of_log_projection log_projection ha h kind y
  obtain ⟨E,he,_,hc,hE⟩ := zeta_log_projection D hd.pi
  refine ⟨E,hc,fun i => ?_⟩
  obtain ⟨h0,h1⟩ := logList_regular hl i
  have hg : E (log (z i)) = D (log (z i)) := hE _ (by rw [exp_log h0]; exact ha i)
  rw [← e]
  cases kind i with
  | none => exact hg
  | some b =>
    change E (branchValue b (z i)) = D (branchValue b (z i))
    rw [he.branch b (ha i) h0 h1, hd.branch b (ha i) h0 h1, hg]

theorem root_mem_zetaConstants {x : ℂ} (hf : IsOfFinOrder x) (b : Bool) :
    branchValue b x ∈ zetaConstants := by
  have hn := norm_ne_zero_iff.mp (hf.norm_eq_one.trans_ne one_ne_zero)
  let ξ := Units.mk0 x hn
  have hu : IsOfFinOrder ξ := by
    obtain ⟨n,hp,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hp,Units.ext (by rw [Units.val_pow_eq_pow_val]; exact e)⟩
  have he : upper x = li2 x := by
    by_cases h : x = 1
    · simp [h,upper,piC]
    exact upper_off_cut (offCut_of_norm_le_one hf.norm_eq_one.le h)
  rw [branchValue,he,ite_self]
  change li2 ξ ∈ zetaConstants
  rw [← root_pathLi_two hu]
  exact pathLi_mem_zetaConstants 0 hu

theorem transcendental_over_zetaConstants_iff {x : ℂ} (ha : IsAlgebraic ℚ x) (b : Bool) :
    Transcendental zetaConstants (branchValue b x) ↔ x ≠ 0 ∧ ¬IsOfFinOrder x := by
  constructor
  · intro ht
    have h : branchValue b x ∉ zetaConstants := fun hm =>
      ht (isAlgebraic_algebraMap (A := ℂ) (⟨_,hm⟩ : zetaConstants))
    exact ⟨fun hx => h (by simp [branchValue,hx]),fun hf => h (root_mem_zetaConstants hf b)⟩
  · rintro ⟨h0,hf⟩
    exact algebraicIndependent_unique_type_iff.mp
      (independent_over_zetaConstants (fun _ : Unit => ha)
        (multiplicativelyIndependent_singleton h0 hf) (fun _ => some b))

end Li2Project
