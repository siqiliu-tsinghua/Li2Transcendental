module

public import Li2Project.Orbit.Words

/-! A second reduction of T2 and T3 using only the finite motions. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence PrimeOrbit Polynomial

theorem t2_of_motion (hπ : Transcendental qbar piC)
    (h : ∀ (p : Nat.Primes) (n : ℕ), Preserves values (move p n values)) : T2 := by
  intro q h0 h1 hm
  obtain ⟨p,hv⟩ := exists_vp_ne_zero h0 h1 hm
  let i := Coord.L ⟨q,h0,h1⟩
  let a : ℂ := vp p q
  let b : ℂ := vp p (1-q)
  let f := C (li2 q) + C (a * logB q) * X - C (a*b/2) * X^2
  have hf : f.natDegree ≠ 0 := by
    intro hc
    have he := coeff_eq_zero_of_natDegree_lt (p := f) (n := 1) (by omega)
    have ha : a ≠ 0 := Int.cast_ne_zero.mpr hv
    have hb := logB_ne_zero (z := (q : ℂ)) (by exact_mod_cast h0) (by exact_mod_cast h1)
    simp [f, ha, hb] at he
  have ht := moveOne_polynomial (s := {Coord.pi}) (i := i) _ (h p)
    (fun n j hj => by obtain rfl := Set.mem_singleton_iff.mp hj; rfl) f hf
    (by intro n; simp [f,a,b,move,i,formula,values]; ring)
  rw [Set.image_singleton] at ht
  have hd : AlgebraicIndependent qbar (piPair (li2 q)) :=
    (piPair_iff _).mpr ⟨hπ,IntermediateField.transcendental_adjoin_iff.mpr ht⟩
  exact ⟨hd,piPair_upper_rat hd⟩

theorem t3_of_translation (hb : AlgebraicIndependent qbar base)
    (h : ∀ (p : OddPrime) (t : ℂ), Preserves family (translate p t)) : T3 := by
  let j : Option Nat.Primes → Option Nat.Primes ⊕ OddPrime := Sum.inl
  refine algebraicIndependent_of_set_of_finite (Set.range j) ?_ ?_
  · rw [← algebraicIndependent_equiv (Equiv.ofInjective j Sum.inl_injective)]
    exact hb
  intro s _ _ i hi hs
  rcases i with r|p
  · exact (hi ⟨r,rfl⟩).elim
  apply moveOne (translate p) (h p)
  · intro t i hi
    have he : i ≠ .inr p := fun e => hs (e ▸ hi)
    simp [translate,he]
  apply Set.infinite_range_of_injective
  intro t u he
  have hd : (diagValue p : ℂ) ≠ 0 := by exact_mod_cast (diagValue_pos p).ne'
  simp [translate,hd] at he
  exact he

end Li2Project
