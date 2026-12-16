module

public import Li2Project.Conditional.Rational
public import Li2Project.Dilog.PrimeRatio
import Li2Project.Catalan.Symmetric
import Li2Project.Orbit.Derivations

/-!
Deleting log 2 frees the 2-direction. It annihilates the odd reciprocals
and all prime ratios in the extended T3, and can now move an additional
rational dilogarithm. In particular all reciprocal primes may be used.
-/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence

attribute [local instance] primeValFact

abbrev OddCoreIndex := ((Option Unit ⊕ OddPrime) ⊕ OddPrime) ⊕ PrimeRatio

def oddCore : OddCoreIndex → ℂ :=
  withPrimeRatios ∘ Sum.map (Sum.map (Sum.map id Subtype.val) id) id

theorem oddCore_independent : AlgebraicIndependent qbar oddCore :=
  withPrimeRatios_independent.comp _
    (((Function.injective_id.sumMap Subtype.val_injective).sumMap
      Function.injective_id).sumMap Function.injective_id)

private theorem two_ne_odd (p : OddPrime) : twoPrime ≠ p.val :=
  fun he => p.property (congrArg Subtype.val he.symm)

theorem PrimeVelocity.oddCore_fixed {D : CDer} (hd : PrimeVelocity twoPrime D)
    (i : OddCoreIndex) : D (oddCore i) = 0 := by
  rcases i with (((i|p)|s)|x)
  · exact hd.pair_fixed i
  · exact (hd.1.2 p).trans (ite_eq_right (two_ne_odd p))
  · have h := hd.toAction.2 _ (reciprocal_pos s).ne' (reciprocal_lt_one s).ne
    rw [vp_two_reciprocal, Int.cast_zero, zero_mul] at h
    change D (li2 (s.val.val : ℂ)⁻¹) = 0
    simpa only [reciprocal, Rat.cast_inv, Rat.cast_natCast] using h
  · change D (li2 x.arg) = 0
    have hv : vp twoPrime x.arg = 0 := by
      rw [PrimeRatio.arg, div_eq_mul_inv, vp_mul _ (by exact_mod_cast x.num.val.property.ne_zero)
        (inv_ne_zero (by exact_mod_cast x.den.val.property.ne_zero)), vp_inv]
      simp [two_ne_odd]
    rw [hd.toAction.2 x.arg x.arg_pos.ne' x.arg_lt_one.ne, hv, Int.cast_zero, zero_mul]

/-- One may retain all the odd prime ratios and choose either lip. -/
theorem independent_replace_two (b : Bool) {q : ℚ} (h : vp twoPrime q ≠ 0) :
    AlgebraicIndependent qbar (Sum.elim oddCore fun _ : Unit => ratValue b q) := by
  refine independent_of_prime_diagonal oddCore_independent _ _ (fun _ => twoPrime)
    (fun _ => ?_) (fun _ => h) (fun _ _ hn => (hn (Subsingleton.elim ..)).elim)
  obtain ⟨D,hd⟩ := prime_velocity twoPrime
  exact ⟨D, hd.toAction, hd.oddCore_fixed⟩

theorem independent_add_half :
    AlgebraicIndependent qbar (Sum.elim oddCore fun _ : Unit => li2 (1/2)) := by
  have hv : vp twoPrime (1/2) = -1 := by
    rw [one_div, vp_inv]
    change -vp twoPrime (twoPrime.val : ℚ) = -1
    rw [vp_prime, ite_eq_left rfl]
  have h := independent_replace_two false (q := 1/2) (by rw [hv]; norm_num)
  simpa only [ratValue, Bool.false_eq_true, ↓reduceIte, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat] using h

/-- T3 with the two prime index sets interchanged. -/
def allReciprocals : Option OddPrime ⊕ Nat.Primes → ℂ :=
  Sum.elim (fun i => i.elim piC (fun p => base (some p.val)))
    (fun p => li2 (p.val : ℂ)⁻¹)

private def recipIndex : Option OddPrime ⊕ Nat.Primes → OddCoreIndex ⊕ Unit
  | .inl none => .inl (.inl (.inl (.inl none)))
  | .inl (some p) => .inl (.inl (.inl (.inr p)))
  | .inr p => if h : p.val = 2 then .inr () else .inl (.inl (.inr ⟨p,h⟩))

private theorem recipIndex_injective : Function.Injective recipIndex := by
  rintro ((_ | p) | p) ((_ | r) | r) <;> simp only [recipIndex]
  all_goals try split_ifs
  all_goals simp
  exact Subtype.ext (by simp_all)

theorem allReciprocals_independent : AlgebraicIndependent qbar allReciprocals := by
  have he : allReciprocals = (Sum.elim oddCore fun _ : Unit => li2 (1/2)) ∘ recipIndex := by
    funext i
    rcases i with ((_ | p) | p)
    · rfl
    · rfl
    by_cases hp : p.val = 2
    · simp [allReciprocals, recipIndex, hp, one_div]
    · rw [Function.comp_apply, recipIndex, dite_eq_right hp]
      rfl
  rw [he]
  exact independent_add_half.comp _ recipIndex_injective

/-- Simultaneous replacement of *all* prime logarithms by one chosen
nonzero integral power per prime, including negative powers. -/
theorem prime_powers_independent (n : Nat.Primes → ℤ) (b : Nat.Primes → Bool)
    (hn : ∀ p, n p ≠ 0) :
    AlgebraicIndependent qbar (Sum.elim (piPair catalan) fun p =>
      ratValue (b p) ((p.val : ℚ) ^ n p)) := by
  have hv (p r : Nat.Primes) : vp p ((r.val : ℚ) ^ n r) =
      n r * (if p = r then 1 else 0) := by
    rw [← vp_prime]
    exact padicValRat.zpow _
  refine independent_of_prime_diagonal t4_symmetric _ b id ?_ ?_ ?_
  · intro p
    obtain ⟨D,hd⟩ := prime_velocity p
    exact ⟨D,hd.toAction,hd.pair_fixed⟩
  · intro p
    rw [id, hv, ite_eq_left rfl, mul_one]
    exact hn p
  · intro i j h
    rw [id, hv, ite_eq_right h.symm, mul_zero]

end Li2Project
