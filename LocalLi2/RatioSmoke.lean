module

import Li2Project.Dilog.PrimeRatio

open Li2Project

private def p3 : OddPrime := ⟨⟨3, by decide⟩, by decide⟩
private def p5 : OddPrime := ⟨⟨5, by decide⟩, by decide⟩
private def p7 : OddPrime := ⟨⟨7, by decide⟩, by decide⟩
private def p11 : OddPrime := ⟨⟨11, by decide⟩, by decide⟩
private def p13 : OddPrime := ⟨⟨13, by decide⟩, by decide⟩
private def a : PrimeRatio := ⟨(p3,p5),by decide⟩
private def b : PrimeRatio := ⟨(p5,p7),by decide⟩
private def c : PrimeRatio := ⟨(p7,p11),by decide⟩
private def d : PrimeRatio := ⟨(p7,p13),by decide⟩

example : withPrimeRatios (.inr a) = li2 (3/5) := by
  simp [withPrimeRatios, PrimeRatio.arg, PrimeRatio.num, PrimeRatio.den, a, p3, p5]

example : withPrimeRatios (.inl (.inr p7)) = li2 (1/7) := by
  simp [withPrimeRatios, joint, family, p7]

example : commCoeff p3.val p5.val (3/5) = -1 := by decide +kernel
example : commCoeff p3.val p5.val (5/7) = 0 := by decide +kernel

example : (let f := fun x y : PrimeRatio => commCoeff x.num.val x.den.val y.arg
    [[f a a, f a b, f a c, f a d],
     [f b a, f b b, f b c, f b d],
     [f c a, f c b, f c c, f c d],
     [f d a, f d b, f d c, f d d]]) =
    [[-1,0,0,0],[0,-1,0,0],[0,0,-1,0],[0,0,0,-1]] := by
  dsimp only
  simp only [PrimeRatio.diagonal]
  decide +kernel

-- The next endpoint q = 2p + 1 could already interfere with the reciprocal family.
example : commCoeff p3.val p7.val (1/7) = 1 := by decide +kernel

example : AlgebraicIndependent (algebraicClosure ℚ ℂ)
    (Sum.elim (Sum.elim (Sum.elim
      (fun i : Option Unit => i.elim (Real.pi : ℂ) (fun _ => (catalan : ℂ)))
      (fun p : Nat.Primes => (Real.log (p.val : ℝ) : ℂ)))
      (fun s : OddPrime => li2 (s.val.val : ℂ)⁻¹))
      (fun x : {a : OddPrime × OddPrime //
        a.1.val.val < a.2.val.val ∧ a.2.val.val < 2 * a.1.val.val} =>
        li2 (((x.val.1.val.val : ℚ) / x.val.2.val.val : ℚ) : ℂ))) :=
  withPrimeRatios_independent

#check @Li2Project.PrimeRatio.isolates
#print axioms Li2Project.PrimeRatio.diagonal
#print axioms Li2Project.PrimeRatio.kills_reciprocal
#print axioms Li2Project.PrimeRatio.infinite
#print axioms Li2Project.PrimeRatio.isolates
#print axioms Li2Project.withPrimeRatios_independent
