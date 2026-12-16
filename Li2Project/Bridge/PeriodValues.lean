module

public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Velocity
import OAI.NumberTheory.Transcendence.Proofs.CommonPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis

/-! Period inputs used for roots of unity and the mixed zeta and L-value families. -/

public section

namespace Li2Project.Bridge
open OAI.NumberTheory.Transcendence Curves MixedTate

theorem polylogVelocity : PolylogVelocityTheorem := PolylogVelocityTheorem.assembled

theorem pathConjugates : PathConjugates := PathConjugates.assembled

theorem hoffmanRealization : Hoffman.Realization := Hoffman.Realization.assembled

theorem hoffmanGenerators : Hoffman.FreeGenerators := Hoffman.FreeGenerators.assembled

theorem mzvOverOne : MZVOver F1 := MZVOverOne.assembled

theorem dirichletOverOne : DirichletOver F1 := DirichletOverOne.assembled

end Li2Project.Bridge
