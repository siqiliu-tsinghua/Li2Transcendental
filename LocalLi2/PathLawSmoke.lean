module

import Li2Project.Rank.Law

open Li2Project.Rank
open OAI.NumberTheory.Transcendence MixedTate PathSpan

#check @response_of_saturation
#check @velocity_response
#check @path_law

example (D : CDer) :
    ∃ (J : Type) (d : ObsData K J) (Φ : (J × J → ℂ) →ₗ[ℂ] ℂ),
      ∀ (c : Config K) (P : TMatrix (Curves.Word c.α 2)),
        (∀ s, Curves.IsPathMatrix (c.poles s) (c.source s) (c.target s) 2 P) →
          ∀ i j, P.deg i = 2 → P.deg j = 0 → P.logSV i j = 0 →
            Φ (fun t => (d.obs (fun _ => P) (.low t.1) *
              d.obs (fun _ => P) (.low t.2)) i j) = P.toSys.velocityR D i j :=
  rational_path_law D

#print axioms Li2Project.Rank.response_of_saturation
#print axioms Li2Project.Rank.velocity_response
#print axioms Li2Project.Rank.rational_path_law
