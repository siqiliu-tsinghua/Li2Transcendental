module

import Li2Project.Dilog.DegreeTwo

open Li2Project OAI.NumberTheory.Transcendence Curves MixedTate

#check @Period.velocity_ab_add
#check @Period.root_pathLi_zero
#check @degree_two_projection
#check @cyclotomic_direction

example (z : ℂ) (hz : z ^ 35 = 1) : li2 z ∈ cyclotomicPolylogField :=
  root_li2_mem_cyclotomic (isOfFinOrder_iff_pow_eq_one.mpr ⟨35,by decide,hz⟩)

example (p r : Nat.Primes) :
    ∃ D : CDer, F1 ≤ D.constField ∧
      (∀ (ξ : ℂˣ), IsOfFinOrder ξ → ∀ n : ℕ, D (pathLi (n+1) ξ) = 0) ∧
      (∀ (b : Bool) (q : ℚ), D (ratValue b q) = (liSymbol q (p,r) : ℂ)) := by
  obtain ⟨D,h,e⟩ := cyclotomic_direction p r
  exact ⟨D,F1_le_cyclotomic.trans h,fun _ hf n => h (pathLi_mem_cyclotomic n hf),e⟩

#print axioms Li2Project.degree_two_projection
#print axioms Li2Project.root_li2_mem_cyclotomic
#print axioms Li2Project.cyclotomic_projection
#print axioms Li2Project.cyclotomic_direction
