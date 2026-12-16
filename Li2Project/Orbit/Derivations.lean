module

public import Li2Project.Algebra.Base
public import Li2Project.Conditional.Geometric
import Li2Project.Bridge.Geometric

/-! The actual geometric period inputs. No geometric classes are left as
parameters. Quantification over points and primes is inside each action. -/

public section

namespace Li2Project
open OAI.NumberTheory.Transcendence Curves MixedTate

attribute [local instance] Bridge.freeLine Bridge.oneKummer Bridge.geometricGeneric

theorem weight_realization : ∃ D : CDer, WeightAction D := by
  obtain ⟨D,hπ,hl,hz⟩ := weight_of_geometric Bridge.mtPaths Bridge.mtGeo Bridge.oneGeometric
  exact ⟨D,weightAction_of_offCut D hπ hl hz⟩

theorem prime_velocity (p : Nat.Primes) : ∃ E : CDer, PrimeVelocity p E :=
  prime_velocity_of_geometric Bridge.mtPaths Bridge.mtGeo Bridge.oneGeometric
    base_independent p

theorem prime_action (p : Nat.Primes) : ∃ E : CDer, PrimeAction p E := by
  obtain ⟨E,h⟩ := prime_velocity p
  exact ⟨E,h.toAction⟩

end Li2Project
