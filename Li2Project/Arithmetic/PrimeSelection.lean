module

public import Li2Project.Arithmetic.PrimeSlice
public import Li2Project.Arithmetic.PrimeRatio

/-! Choose a basis in each new prime row, retaining all previously
specified reciprocal arguments and near-unit odd prime ratios. -/

@[expose] public noncomputable section

namespace Li2Project.PrimeSlice

def seed (p : Nat.Primes) : Set ℚ :=
  {q | (∃ s : OddPrime, s.val = p ∧ q = reciprocal s) ∨
    ∃ x : PrimeRatio, x.den.val = p ∧ q = x.arg}

theorem seed_subset (p : Nat.Primes) : seed p ⊆ points p := by
  rintro q (⟨s,rfl,rfl⟩ | ⟨x,rfl,rfl⟩)
  · exact ⟨1, Nat.one_pos, s.val.property.one_lt, by simp [reciprocal]⟩
  · exact ⟨x.num.val.val, x.num.val.property.pos, x.lt, rfl⟩

theorem seed_independent (p : Nat.Primes) : LinearIndepOn ℚ (row p) (seed p) := by
  change LinearIndependent ℚ (fun q : seed p => row p q.val)
  refine linearIndependent_iff'.mpr fun S c hc => ?_
  have hcoord (r : Below p) : ∑ i ∈ S, c i * row p i.val r = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc r
  have ratio (i : seed p) (hi : i ∈ S) (x : PrimeRatio) (hp : x.den.val = p)
      (he : i.val = x.arg) : c i = 0 := by
    subst p
    let r : Below x.den.val := ⟨x.num.val, (mem_below ..).mpr x.lt⟩
    have e := hcoord r
    have hd : row x.den.val i.val r = -1 := by
      change liSymbol i.val (x.num.val,x.den.val) = -1
      rw [he, liSymbol, PrimeRatio.diagonal, ite_eq_left rfl]
      norm_num
    rw [Finset.sum_eq_single_of_mem i hi, hd] at e
    · simpa using e
    · intro j _ hne
      suffices row x.den.val j.val r = 0 by rw [this, mul_zero]
      change liSymbol j.val (x.num.val,x.den.val) = 0
      rcases j.property with ⟨s,_,hs⟩ | ⟨y,_,hy⟩
      · rw [hs, liSymbol, PrimeRatio.kills_reciprocal, Int.cast_zero]
      · have hxy : x ≠ y := fun h => hne (Subtype.ext (by rw [hy,he,h]))
        rw [hy, liSymbol, PrimeRatio.diagonal, ite_eq_right hxy, Int.cast_zero]
  intro i hi
  rcases i.property with ⟨s,hp,he⟩ | ⟨x,hp,he⟩
  · subst p
    let r : Below s.val := ⟨twoPrime, (mem_below ..).mpr (oddPrime_gt_two s)⟩
    have e := hcoord r
    have hd : row s.val i.val r ≠ 0 := by
      change liSymbol i.val (twoPrime,s.val) ≠ 0
      rw [he, liSymbol]
      exact Int.cast_ne_zero.mpr (commCoeff_diag_ne s)
    rw [Finset.sum_eq_single_of_mem i hi] at e
    · exact (mul_eq_zero.mp e).resolve_right hd
    · intro j hj hne
      rcases j.property with ⟨t,ht,het⟩ | ⟨x,hx,hex⟩
      · have heq : t = s := Subtype.ext ht
        exact (hne (Subtype.ext (by rw [het,he,heq]))).elim
      · rw [ratio j hj x hx hex, zero_mul]
  · exact ratio i hi x hp he

def chosen (p : Nat.Primes) : Set ℚ := (seed_independent p).extend (seed_subset p)

theorem chosen_subset (p : Nat.Primes) : chosen p ⊆ points p :=
  (seed_independent p).extend_subset (seed_subset p)

theorem seed_chosen (p : Nat.Primes) : seed p ⊆ chosen p :=
  (seed_independent p).subset_extend (seed_subset p)

theorem chosen_independent (p : Nat.Primes) :
    LinearIndependent ℚ (fun q : chosen p => row p q.val) :=
  (seed_independent p).linearIndepOn_extend (seed_subset p)

theorem chosen_span (p : Nat.Primes) :
    Submodule.span ℚ (Set.range fun q : chosen p => row p q.val) = ⊤ := by
  rw [← Set.image_eq_range, chosen, (seed_independent p).span_image_extend_eq_span_image,
    span_row]

def basis (p : Nat.Primes) : Module.Basis (chosen p) ℚ (Below p → ℚ) :=
  Module.Basis.mk (chosen_independent p) (chosen_span p).ge

theorem basis_eq (p : Nat.Primes) (q : chosen p) : basis p q = row p q.val :=
  Module.Basis.mk_apply ..

/-- Choose the indexing by the lower prime, independently at each denominator. -/
def enumerate (p : Nat.Primes) : Below p ≃ chosen p := by
  let : Finite (chosen p) := (chosen_independent p).finite
  let := Fintype.ofFinite (chosen p)
  apply Fintype.equivOfCardEq
  rw [← Module.finrank_pi ℚ, ← Module.finrank_eq_card_basis (basis p)]

end Li2Project.PrimeSlice
