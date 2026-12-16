import Li2Project.Catalan.Dirichlet

open Li2Project OAI.NumberTheory.Transcendence
open MixedTate

#check @DirichletOverOne.assembled
#check @DirichletOver.all
#check @OneKummerTheory.assembled
#check @logField_le_F1
#check @Exponential.pi_mem_logField
#check @Li2Project.piC_mem_F1
#check @Li2Project.t4
#print Li2Project.t4
#print Li2Project.t4_of_dirichlet

example : AlgebraicIndependent F1 DLIndex.val :=
  DirichletOver.all DirichletOverOne.assembled
example : Transcendental F1 (catalan : ℂ) := by
  rw [← catalan_L_value]
  exact (DirichletOver.all DirichletOverOne.assembled).transcendental DLIndex.catalan.val
example : AlgebraicIndependent (algebraicClosure ℚ ℂ)
    (fun i : Option Unit => i.elim (Real.pi : ℂ) (fun _ =>
      ((∑' j : ℕ, (-1 : ℝ)^j / ((2*j+1 : ℕ) : ℝ)^2 : ℝ) : ℂ))) := Li2Project.t4
example : Transcendental ℚ Real.pi := Li2Project.pi_transcendental
example : Transcendental ℚ catalan := Li2Project.catalan_transcendental

#print axioms OAI.NumberTheory.Transcendence.MixedTate.DirichletOverOne.assembled
#print axioms OAI.NumberTheory.Transcendence.MixedTate.OneKummerTheory.assembled
#print axioms Li2Project.catalan_L_value
#print axioms Li2Project.piC_mem_F1
#print axioms Li2Project.t4
#print axioms Li2Project.catalan_transcendental
#print axioms Li2Project.pi_transcendental

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    if [`Li2Project.Catalan.Symmetric, `Li2Project.Conditional.Symmetric,
        `Li2Project.Catalan.Orbit].contains m || (`FourRows).isPrefixOf m then
      throwError "Unexpected import in the short proof {m}"
