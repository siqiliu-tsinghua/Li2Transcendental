module

import Li2Project.Conditional.Joint
import Li2Project.Algebra.Base
import Li2Project.Catalan.Symmetric

open Li2Project OAI.NumberTheory.Transcendence
open MixedTate Curves

example [FreeLine] [OneKummerTheory] [GeometricGeneric] (hp : MTPaths)
    (hg : MTGeo) (ho : OneGeometric) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (Sum.elim (Sum.elim (piPair (catalan : ℂ))
        (fun p : Nat.Primes => (Real.log (p.val : ℝ) : ℂ)))
          (fun p : OddPrime => li2 (p.val.val : ℂ)⁻¹)) :=
  joint_of_velocity t4_symmetric (prime_velocity_of_geometric hp hg ho base_independent)

#check @prime_velocity_of_geometric
#check @PrimeVelocity.toAction
#print axioms Li2Project.prime_velocity_of_geometric
#print axioms Li2Project.PrimeVelocity.toAction
#print axioms Li2Project.PrimeVelocity.catalan_fixed
#print axioms Li2Project.pairLogs_of_velocity
#print axioms Li2Project.joint_of_velocity
