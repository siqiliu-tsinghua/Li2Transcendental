module

import Li2Project.Catalan.Winding
open Li2Project Li2Project.Symmetric Li2Project.Symmetric.Etale Li2Project.Magnus
open OAI.NumberTheory.Transcendence Curves

#check @Etale.Rel.map
#check @Etale.push_eval
#check @Etale.Rel.displacement
#check @Etale.Rel.gamma_mem
#print axioms Li2Project.Symmetric.Etale.chart
#print axioms Li2Project.Symmetric.Etale.Rel.map
#print axioms Li2Project.Symmetric.Etale.push_eval
#print axioms Li2Project.Symmetric.Etale.turns_loop
#print axioms Li2Project.Symmetric.Etale.Rel.displacement
#print axioms Li2Project.Symmetric.Etale.Rel.gamma_mem

example [FreeLine] [ProGalois] :
    ∃ σ : Gal(ℂ/ℚ), KummerChoice σ ∧ ∀ d : Bool, ∃ q : ProPath x y,
      Rel σ (.of (gamma d)) q ∧
      push σ x y (positiveBasis.betti ℤ_[2] 2 (gamma d)) = words q ∧
      words (q.trans (ProPath.of (gamma d)).symm) - 1 ∈ J ℤ_[2] ^ 2 := by
  obtain ⟨σ, h⟩ := exists_kummerChoice
  refine ⟨σ,h,fun d => ?_⟩
  obtain ⟨q,e⟩ := exists_rel (σ := σ) (a := x) (b := y)
    (by rw [x_coe, map_neg, h.fixes_I]) h.fixes_I (.of (gamma d))
  refine ⟨q, e, ?_, e.gamma_mem h⟩
  simpa only [words, PathBasis.proBetti_of] using push_eval e
