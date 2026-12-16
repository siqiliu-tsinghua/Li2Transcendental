module

public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod

/-! Multiplicative independence of indexed nonzero complex numbers
is tested by adjoining a single copy of the Tate period to the logs. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence Complex

variable {ι : Type*}

/-- No finite multiplicative relation with integer exponents. -/
def MultiplicativelyIndependent (z : ι → ℂ) : Prop :=
  (∀ i, z i ≠ 0) ∧ ∀ (s : Finset ι) (c : ι → ℤ),
    ∏ i ∈ s, z i ^ c i = 1 → ∀ i ∈ s, c i = 0

def logList (z : ι → ℂ) (i : Option ι) : ℂ := i.elim tatePeriod (fun j => log (z j))

theorem logList_independent_iff (z : ι → ℂ) :
    LinearIndependent ℚ (logList z) ↔ MultiplicativelyIndependent z := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  constructor
  · intro hl
    have hn (i) : z i ≠ 0 := by
      intro e
      exact hl.ne_zero (some i) (by simp [logList,e])
    refine ⟨hn,?_⟩
    intro s c h i hi
    have he : exp (∑ j ∈ s, c j • log (z j)) = 1 := by
      rw [exp_sum]
      simpa only [zsmul_eq_mul, exp_int_mul, exp_log (hn _)] using h
    obtain ⟨m,hm⟩ := exp_eq_one_iff.mp he
    let d (j : Option ι) := j.elim (-m) c
    have hd : ∑ j ∈ s.insertNone, d j • logList z j = 0 := by
      rw [Finset.sum_insertNone]
      change (-m) • tatePeriod + ∑ j ∈ s, c j • log (z j) = 0
      rw [hm, neg_smul, zsmul_eq_mul]
      exact neg_add_cancel _
    exact linearIndependent_iff'.mp hl _ d hd (some i) (Finset.some_mem_insertNone.mpr hi)
  · rintro ⟨hn,h⟩
    refine linearIndependent_iff'.mpr fun s c hc i hi => ?_
    have he : ∏ j ∈ s.eraseNone, z j ^ c (some j) = 1 := by
      rw [← exp_zero, ← hc, exp_sum, Finset.prod_eraseNone]
      refine Finset.prod_congr rfl ?_
      rintro (_ | j) _
      · change 1 = exp (c none • tatePeriod)
        rw [zsmul_eq_mul, exp_int_mul, exp_tatePeriod, one_zpow]
      · change z j ^ c (some j) = exp (c (some j) • log (z j))
        rw [zsmul_eq_mul, exp_int_mul, exp_log (hn j)]
    have hg := h s.eraseNone (fun j => c (some j)) he
    cases i with
    | some j => exact hg j (Finset.mem_eraseNone.mpr hi)
    | none =>
      rw [Finset.sum_eq_single_of_mem none hi] at hc
      · change c none • tatePeriod = 0 at hc
        rw [zsmul_eq_mul, mul_eq_zero, Int.cast_eq_zero] at hc
        exact hc.resolve_right tatePeriod_ne_zero
      · rintro (_ | j) hj hne
        · contradiction
        · rw [show c (some j) = 0 from hg j (Finset.mem_eraseNone.mpr hj), zero_smul]

theorem multiplicativelyIndependent_singleton {x : ℂ}
    (hx : x ≠ 0) (hf : ¬IsOfFinOrder x) :
    MultiplicativelyIndependent (fun _ : Unit => x) := by
  refine ⟨fun _ => hx,?_⟩
  intro s c h i hi
  rw [Finset.prod_eq_single_of_mem i hi (fun j _ hji => (hji (Subsingleton.elim j i)).elim)] at h
  exact not_ne_iff.mp (fun hn => hf (isOfFinOrder_iff_zpow_eq_one.mpr ⟨c i, hn, h⟩))

end Li2Project
