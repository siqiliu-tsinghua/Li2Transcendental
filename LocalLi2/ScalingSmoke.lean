module

import Li2Project.Conditional.Scaling
import Li2Project.Conditional.Geometric

open Li2Project Li2Project.Scaling OAI.NumberTheory.Transcendence
open MixedTate Curves

example (z : Point) :
    P z 0 1 = logB z.val ∧ P z 0 2 = li2 z.val ∧
    P z 1 2 = tatePeriod * Complex.log z.val := ⟨rfl,rfl,rfl⟩

example (z : Point) :
    scaled 2 (.dilog z 0 1) = 2 * logB z.val ∧
    scaled 2 (.dilog z 0 2) = 4 * li2 z.val ∧
    scaled 2 (.dilog z 1 2) = 4 * tatePeriod * Complex.log z.val := by
  rw [scaled_eq]
  simp [value,degree,P,UT3.period]
  all_goals constructor <;> first | ring1 | (constructor <;> ring)

example [FreeLine] [OneKummerTheory] [GeometricGeneric] (hp : MTPaths)
    (hg : MTGeo) (ho : OneGeometric) : T1 ∧ ∀ t : ℂ, Preserves value (scaled t) := by
  obtain ⟨D,hπ,hl,hz⟩ := weight_of_geometric hp hg ho
  have h := Scaling.preserves (weightAction_of_offCut D hπ hl hz)
  exact ⟨t1_of_scaling (h 2), h⟩

#check @preserves_scaling
#check @Scaling.preserves
#print axioms Li2Project.weightAction_of_offCut
#print axioms Li2Project.t1_of_weightAction
#print axioms Li2Project.preserves_scaling
#print axioms Li2Project.Scaling.weighted
#print axioms Li2Project.Scaling.preserves
#print axioms Li2Project.t1_of_scaling
