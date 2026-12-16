module

public import Li2Project.Statements
import Li2Project.Conditional.Symmetric
import Li2Project.Algebra.Base
import Li2Project.Bridge.PathInputs

/-! Unconditional independence by the two symmetric paths from −i to i. -/

public section

namespace Li2Project
open OAI.NumberTheory.Transcendence Curves

attribute [local instance] Bridge.freeLine Bridge.proGalois Bridge.curveTopo
  Bridge.perfect Bridge.coverReady

theorem t4_symmetric : T4 :=
  t4_symmetric_of_periods Bridge.pathStability piC_transcendental

theorem catalan_transcendental_of_symmetric : Transcendental ℚ catalan :=
  transcendental_real_of_complex (AlgebraicIndependent.transcendental t4_symmetric (some ()))

end Li2Project
