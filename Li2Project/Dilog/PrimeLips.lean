module

public import Li2Project.Dilog.OddLips
public import Li2Project.Dilog.Lips
public import Li2Project.Dilog.MixedFamily

/-! The two values at 2 can replace π and log 2. Both lips at *every*
prime then occur in one algebraically independent family. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence MixedTate IntermediateField Complex Set

def primeLips (i : Nat.Primes × Bool) : ℂ := branchValue i.2 i.1.val

private def splitPrimes : Bool ⊕ (OddPrime × Bool) ≃ Nat.Primes × Bool where
  toFun := Sum.elim (fun b => (twoPrime,b)) (fun i => (i.1.val,i.2))
  invFun i := if h : i.1.val = 2 then .inl i.2 else .inr (⟨i.1,h⟩,i.2)
  left_inv := by
    rintro (b | ⟨p,b⟩)
    · rfl
    · simp only [Sum.elim_inr, p.property, ↓reduceDIte]
  right_inv := by
    rintro ⟨p,b⟩
    by_cases h : p.val = 2
    · have e : p = twoPrime := Subtype.ext h
      subst p
      rfl
    · simp only [h, ↓reduceDIte, Sum.elim_inr]

theorem two_lips_mem {K : IntermediateField qbar ℂ}
    (hπ : piC ∈ K) (hl : (Real.log 2 : ℂ) ∈ K) (b : Bool) : branchValue b 2 ∈ K := by
  have hp := K.div_mem (K.pow_mem hπ 2) (K.natCast_mem 4)
  have hi := K.mul_mem (K.mul_mem (I_mem_field K) hπ) hl
  cases b
  · change li2 2 ∈ K
    rw [li2_two]
    exact K.sub_mem hp hi
  · change upper 2 ∈ K
    rw [upper_two]
    exact K.add_mem hp hi

theorem primeLips_of_two {K : IntermediateField qbar ℂ}
    (hc : K ≤ zetaWithLogTwo)
    (ht : AlgebraicIndependent K (fun b => branchValue b 2)) :
    AlgebraicIndependent K primeLips := by
  apply (algebraicIndependent_equiv (R := ↥K) (f := primeLips) splitPrimes).mp
  have e : primeLips ∘ splitPrimes =
      Sum.elim (fun b => branchValue b 2) (lips oddPoint) := by
    funext i
    rcases i with b | ⟨p,b⟩
    · change branchValue b ((2 : ℕ) : ℂ) = branchValue b 2
      rw [Nat.cast_ofNat]
    · change branchValue b (p.val.val : ℂ) = branchValue b (p.val.val : ℝ)
      rw [ofReal_natCast]
  rw [e]
  refine ai_sum_iff'.mpr ⟨ht,odd_lips_independent.mono_base ?_⟩
  apply adjoinSet_le_iff.mpr
  have hπ := zetaConstants_le_logTwo pi_mem_zetaConstants
  exact ⟨hc,range_subset_iff.mpr (two_lips_mem hπ logTwo_mem_zetaWithLogTwo)⟩

theorem two_lips_independent :
    AlgebraicIndependent qbar (fun b => branchValue b 2) := by
  have ha : IsAlgebraic ℚ (2 : ℂ) := by simpa using isAlgebraic_ratCast ℚ 2
  exact (independent_lips_iff ha).mpr (by norm_num)

theorem primeLips_independent : AlgebraicIndependent qbar primeLips :=
  ai_bot.mp (primeLips_of_two bot_le (ai_bot.mpr two_lips_independent))

theorem zetaAndL_with_primeLips :
    AlgebraicIndependent qbar (Sum.elim zetaAndL primeLips) := by
  have h : AlgebraicIndependent qbar (Sum.elim zetaAndL (fun b => branchValue b 2)) := by
    rw [ai_sum_comm,ai_sum_iff]
    exact ⟨two_lips_independent,zetaAndL_independent.mono_base (adjoin_le_iff.mpr
      (range_subset_iff.mpr (two_lips_mem piC_mem_F1 logTwo_mem_F1)))⟩
  obtain ⟨hs,ht⟩ := ai_sum_iff.mp h
  exact ai_sum_iff.mpr ⟨hs,primeLips_of_two (adjoin_le_iff.mpr
    (range_subset_iff.mpr fun i => zetaConstants_le_logTwo (zetaAndL_mem i))) ht⟩

end Li2Project
