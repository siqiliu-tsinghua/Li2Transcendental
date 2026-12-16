module

public import Li2Project.Statements
import Li2Project.Bridge.OneField
import Li2Project.Algebra.Base
import Li2Project.Conditional.Dirichlet
import Li2Project.Bridge.PeriodValues

public section

namespace Li2Project
open OAI.NumberTheory.Transcendence.MixedTate

/-- Joint independence of π and the real Catalan series, via the mod-four character. -/
theorem t4 : T4 :=
  t4_of_dirichlet piC_transcendental piC_mem_F1
    (DirichletOver.all Bridge.dirichletOverOne)

theorem catalan_transcendental : Transcendental ℚ catalan :=
  catalan_transcendental_of_t4 t4

end Li2Project
