module

public import Li2Project.Dilog.RationalLips

/-! At the odd primes we can take both lips simultaneously, and
still keep log 2 as well as π, MZVs and cyclotomic polylogarithms. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence MixedTate IntermediateField Complex Set

def zetaWithLogTwo : IntermediateField qbar ℂ :=
  zetaConstants.adjoinSet {(Real.log 2 : ℂ)}

theorem zetaConstants_le_logTwo : zetaConstants ≤ zetaWithLogTwo := le_adjoinSet ..

theorem logTwo_mem_zetaWithLogTwo : (Real.log 2 : ℂ) ∈ zetaWithLogTwo :=
  subset_adjoinSet _ _ (mem_singleton _)

theorem logTwo_mem_F1 : (Real.log 2 : ℂ) ∈ F1 := by
  have h : base (some twoPrime) ∈ F1 := logs_le_F1 (subset_adjoin _ _ (mem_range_self _))
  change (Real.log ((2 : ℕ) : ℝ) : ℂ) ∈ F1 at h
  simpa only [Nat.cast_ofNat] using h

theorem zetaWithLogTwo_le : zetaWithLogTwo ≤ zetaPolylogField :=
  adjoinSet_le_iff.mpr ⟨zetaConstants_le,singleton_subset_iff.mpr
    (cyclotomic_le_zeta (F1_le_cyclotomic logTwo_mem_F1))⟩

def oddPoint (p : OddPrime) : ℝ := p.val.val

theorem odd_point_gt (p : OddPrime) : 1 < oddPoint p := by
  unfold oddPoint
  exact_mod_cast p.val.property.one_lt

theorem odd_logs_over_log_two :
    AlgebraicIndependent zetaWithLogTwo (fun i => log (oddPoint i)) := by
  refine CDer.algebraicIndependent_of_triangular (fun _ => (0 : ℕ)) fun p => ?_
  obtain ⟨D,hd,_,hc⟩ := zeta_prime_velocity p.val
  have h2 : D (Real.log 2 : ℂ) = 0 := by
    have hn : p.val ≠ twoPrime := fun h => p.property (congrArg Subtype.val h)
    have h : D (Real.log ((2 : ℕ) : ℝ) : ℂ) = 0 := (hd.1.2 twoPrime).trans (ite_eq_right hn)
    simpa only [Nat.cast_ofNat] using h
  have h (r : OddPrime) : D (log (oddPoint r)) = if p.val = r.val then 1 else 0 := by
    rw [← ofReal_log (zero_lt_one.trans (odd_point_gt r)).le]
    exact hd.1.2 _
  refine ⟨D,adjoinSet_le_iff.mpr ⟨hc,singleton_subset_iff.mpr h2⟩,?_,?_⟩
  · rw [h,ite_eq_left rfl]
    exact one_ne_zero
  · intro r hr _
    rw [h,ite_eq_right (fun e => hr (Subtype.ext e.symm))]

theorem odd_symbols_independent :
    LinearIndependent ℚ (fun p : OddPrime => liSymbol (p.val.val : ℚ)) := by
  have h := (zeta_independent_iff reciprocal (fun _ => false)).mp
    (by simpa [ratValue,reciprocal] using zeta_reciprocals)
  simpa only [Function.comp_def,Pi.neg_def,reciprocal,liSymbol_inv,neg_neg] using h.neg

theorem odd_lower_over_zeta :
    AlgebraicIndependent zetaPolylogField (fun i => li2 (oddPoint i)) := by
  simpa [ratValue,oddPoint] using (zeta_independent_iff
    (fun p : OddPrime => (p.val.val : ℚ)) (fun _ => false)).mpr odd_symbols_independent

theorem odd_lips_independent : AlgebraicIndependent zetaWithLogTwo (lips oddPoint) := by
  apply lips_of_lower odd_point_gt (zetaConstants_le_logTwo pi_mem_zetaConstants)
    zetaWithLogTwo_le _ odd_logs_over_log_two odd_lower_over_zeta
  intro i
  apply cyclotomic_le_zeta
  apply F1_le_cyclotomic
  apply algebraic_log_mem_F1
  simp only [oddPoint,ofReal_natCast]
  exact qbar.natCast_mem _

end Li2Project
