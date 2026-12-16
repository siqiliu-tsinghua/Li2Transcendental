import Li2Project.Dilog.Single
import Li2Project.Dilog.Pair
import Li2Project.Dilog.Family

open Li2Project
local notation "k" => algebraicClosure ℚ ℂ

example : T1 := t1
example : T1Iff := t1_iff
example : T1 := t1_by_scaling
example : T2 := t2
example : T2 := t2_by_motion
example : T3 := t3
example : T3 := t3_by_translation

example : Transcendental ℚ (li2 Complex.I) :=
  (t1 _ (Complex.isIntegral_I ℚ).isAlgebraic Complex.I_ne_zero).1

example : Transcendental ℚ (li2 (-1)) := by
  simpa only [Rat.cast_neg,Rat.cast_one] using
    (li2_rat_transcendental_iff (-1)).mpr (by norm_num)

example : Transcendental ℚ (li2 1) ∧ Transcendental ℚ (upper 1) :=
  t1 1 isAlgebraic_one one_ne_zero

example : ¬Transcendental ℚ (li2 0) := by
  rw [li2_zero]
  exact fun h => h isAlgebraic_zero

example (q : ℚ) (hq : q ∈ ([1/2, 2, -2, 1/3, 3/2, 1/5] : List ℚ)) :
    AlgebraicIndependent k (piPair (li2 q)) ∧ AlgebraicIndependent k (piPair (upper q)) := by
  apply t2 q <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hq <;>
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

example : AlgebraicIndependent k (piPair (li2 (1/2))) := by
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    (pi_li2_rat_iff (1/2)).mpr (by norm_num)

example : AlgebraicIndependent k (piPair (upper 2)) := by
  simpa only [Rat.cast_ofNat] using (pi_upper_rat_iff 2).mpr (by norm_num)

private def p3 : Nat.Primes := ⟨3,by decide⟩
private def p5 : Nat.Primes := ⟨5,by decide⟩
private def s3 : OddPrime := ⟨p3,by decide⟩
private def s5 : OddPrime := ⟨p5,by decide⟩

/- A single operation on the direct sum in §4.2. -/
example : ∃ y, Preserves family y ∧ y (.inl none) = piC ∧
    y (.inl (some twoPrime)) = base (some twoPrime) ∧
    y (.inl (some p3)) = base (some p3) ∧ y (.inl (some p5)) = base (some p5) ∧
    y (.inr s3) = li2 (1/3) + 1 ∧ y (.inr s5) = li2 (1/5) := by
  refine ⟨_,PrimeOrbit.translate_preserves prime_action s3 1,?_⟩
  have h35 : s5 ≠ s3 := by decide
  have h3 : diagValue s3 = 1 := by decide +kernel
  simp [PrimeOrbit.translate,h35,h3,family,one_div]
  norm_num [s3,s5,p3,p5,base,Option.elim]

#print axioms Li2Project.t1
#print axioms Li2Project.t1_iff
#print axioms Li2Project.t1_by_scaling
#print axioms Li2Project.t2
#print axioms Li2Project.t2_by_motion
#print axioms Li2Project.t3
#print axioms Li2Project.t3_by_translation
#print axioms Li2Project.li2_algebraic_iff
#print axioms Li2Project.upper_algebraic_iff
#print axioms Li2Project.li2_rat_transcendental_iff
#print axioms Li2Project.upper_rat_transcendental_iff
#print axioms Li2Project.pi_li2_rat_iff
#print axioms Li2Project.pi_upper_rat_iff

open Lean in
run_cmd do
  for m in (← getEnv).header.moduleNames do
    if [`Li2Project.Catalan.Dirichlet,`Li2Project.Catalan.Symmetric,
        `Li2Project.Catalan.Orbit,`Li2Project.Dilog.Joint].contains m then
      throwError "Unexpected dependency on T4 in the proofs of T1–T3 {m}"
