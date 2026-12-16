module

public import Li2Project.Algebra.JointFamily
import Li2Project.Orbit.Derivations
import Li2Project.Catalan.Symmetric
import Li2Project.Conditional.Joint

/-! Simultaneous independence after adjoining Catalan's constant to T3. -/

public section

namespace Li2Project

theorem joint_independent : AlgebraicIndependent (algebraicClosure ℚ ℂ) joint :=
  joint_of_velocity t4_symmetric prime_velocity

theorem pairLogs_independent : AlgebraicIndependent (algebraicClosure ℚ ℂ) pairLogs :=
  pairLogs_of_velocity t4_symmetric prime_velocity

end Li2Project
