import Li2Project.Catalan.CechOrbit

open Li2Project Li2Project.Symmetric Li2Project.Symmetric.Cellular
open OAI.NumberTheory.Transcendence Curves Cell Groups MumfordTate
open AlgebraicGeometry Matrix

#check @pair_system
#check @pair_cell_comparison
#check @tate_factor
#check @direct_sum_comparison
#check @relative_orbit
#print Li2Project.t4_relative

/-- The degree and both duals are explicit. -/
example :
    letI : FreeLine := FreeLine.assembled
    ∃ (r : pairCell.Frames embedding 2 Index)
      (t : (single (Gm K)).Frames embedding 1 Unit),
      r.hsys.dual = PB.toSys ∧ t.hsys.dual = hTate ∧
      HGeometric (r.hsys.dual.sum t.hsys.dual) ∧
      (r.hsys.dual.sum t.hsys.dual).P.val = Arithmetic.totalP := by
  let : FreeLine := FreeLine.assembled
  obtain ⟨r, hr, hg, he⟩ := direct_sum_comparison
  obtain ⟨t, ht, _⟩ := tate_factor
  refine ⟨r, t, hr, ht, ?_⟩
  rw [ht]
  exact ⟨hg, he⟩

example : AlgebraicIndependent (algebraicClosure ℚ ℂ)
    (fun i : Option Unit => i.elim (Real.pi : ℂ) (fun _ =>
      ((∑' j : ℕ, (-1 : ℝ)^j / ((2*j+1 : ℕ) : ℝ)^2 : ℝ) : ℂ))) := t4_relative

#print axioms Li2Project.Symmetric.Cellular.pair_system
#print axioms Li2Project.Symmetric.Cellular.pair_cell_comparison
#print axioms Li2Project.Symmetric.Cellular.tate_factor
#print axioms Li2Project.Symmetric.Cellular.direct_sum_comparison
#print axioms Li2Project.Symmetric.Cellular.relative_orbit
#print axioms Li2Project.t4_relative
