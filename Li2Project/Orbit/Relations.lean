module

public import Li2Project.Algebra.Pair
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Roots

/-!
Specialization of polynomial relations. The one-coordinate argument works
for arbitrary index sets and with an arbitrary set of fixed coordinates.
-/

@[expose] public noncomputable section

namespace Li2Project
open MvPolynomial

variable {ι κ : Type} {K : Type} [Field K] [Algebra K ℂ]

def PreservesOver (K : Type) [Field K] [Algebra K ℂ] (x y : ι → ℂ) : Prop :=
  ∀ f : MvPolynomial ι K, aeval x f = 0 → aeval y f = 0

abbrev Preserves (x y : ι → ℂ) := PreservesOver (algebraicClosure ℚ ℂ) x y

namespace PreservesOver
variable {x y z : ι → ℂ}

theorem refl (x : ι → ℂ) : PreservesOver K x x := fun _ => id

theorem trans (h : PreservesOver K x y) (k : PreservesOver K y z) :
    PreservesOver K x z := fun p hp => k _ (h p hp)

theorem select (h : PreservesOver K x y) (j : κ → ι) :
    PreservesOver K (x ∘ j) (y ∘ j) := by
  intro p hp
  rw [← aeval_rename] at hp ⊢
  exact h _ hp

theorem subst (h : PreservesOver K x y) (g : κ → MvPolynomial ι K) :
    PreservesOver K (fun i => aeval x (g i)) (fun i => aeval y (g i)) := by
  intro p hp
  rw [← aeval_bind₁] at hp ⊢
  exact h _ hp

theorem coordinates (h : PreservesOver K x y) {a b : κ → ℂ}
    (g : κ → MvPolynomial ι K) (ha : ∀ i, aeval x (g i) = a i)
    (hb : ∀ i, aeval y (g i) = b i) : PreservesOver K a b := by
  simpa only [ha, hb] using h.subst g

/-- Lift a fixed coefficient to a common multivariate expression. -/
theorem lift_adjoin (K : Type) [Field K] [Algebra K ℂ] {s : Set ι} (h : Set.EqOn x y s)
    {a : ℂ} (ha : a ∈ Algebra.adjoin K (x '' s)) :
    ∃ f : MvPolynomial ι K, aeval x f = a ∧ aeval y f = a := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i,hi,rfl⟩ := ha
    exact ⟨X i, aeval_X .., (aeval_X ..).trans (h hi).symm⟩
  | algebraMap r => exact ⟨C r, aeval_C .., aeval_C ..⟩
  | add a b _ _ ha hb =>
    obtain ⟨f,hf,hf'⟩ := ha
    obtain ⟨g,hg,hg'⟩ := hb
    exact ⟨f+g, by rw [map_add, hf, hg], by rw [map_add, hf', hg']⟩
  | mul a b _ _ ha hb =>
    obtain ⟨f,hf,hf'⟩ := ha
    obtain ⟨g,hg,hg'⟩ := hb
    exact ⟨f*g, by rw [map_mul, hf, hg], by rw [map_mul, hf', hg']⟩

theorem univariate (h : PreservesOver K x y) {s : Set ι} (he : Set.EqOn x y s)
    (i : ι) (q : Polynomial (Algebra.adjoin K (x '' s))) (hq : Polynomial.aeval (x i) q = 0) :
    Polynomial.aeval (y i) q = 0 := by
  have lift : ∃ f : MvPolynomial ι K, aeval x f = Polynomial.aeval (x i) q ∧
      aeval y f = Polynomial.aeval (y i) q := by
    clear hq
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨f,hf,hf'⟩ := hp
      obtain ⟨g,hg,hg'⟩ := hq
      exact ⟨f+g, by rw [map_add, map_add, hf,hg], by rw [map_add, map_add, hf',hg']⟩
    | monomial n a =>
      obtain ⟨g,hg,hg'⟩ := lift_adjoin K he a.property
      exact ⟨g * X i ^ n, by simp [Polynomial.aeval_monomial, hg],
        by simp [Polynomial.aeval_monomial, hg']⟩
  obtain ⟨f,hf,hf'⟩ := lift
  exact hf'.symm.trans (h _ (hf.trans hq))

end PreservesOver

/-- An infinite orbit with the other coordinates fixed gives transcendence. -/
theorem moveOne {x : ι → ℂ} {β : Type} {s : Set ι} {i : ι} (y : β → ι → ℂ)
    (horbit : ∀ n, PreservesOver K x (y n)) (hfix : ∀ n, Set.EqOn x (y n) s)
    (hinf : (Set.range fun n => y n i).Infinite) :
    Transcendental (Algebra.adjoin K (x '' s)) (x i) := by
  rintro ⟨q, hq, he⟩
  let A := Algebra.adjoin K (x '' s)
  let f := algebraMap A ℂ
  have h : q.map f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hinf.mono
    rintro _ ⟨n, rfl⟩
    change (q.map f).eval (y n i) = 0
    rw [Polynomial.eval_map]
    exact (horbit n).univariate (hfix n) i _ he
  exact hq (Polynomial.map_injective f (show Function.Injective f from Subtype.val_injective)
    (h.trans (Polynomial.map_zero f).symm))

theorem infinite_polynomial_values (f : Polynomial ℂ) (hf : f.natDegree ≠ 0) :
    (Set.range fun n : ℕ => f.eval (n : ℂ)).Infinite := by
  intro h
  classical
  let S := (Set.range fun n : ℕ => f.eval (n : ℂ))
  have he : (Set.range Nat.cast : Set ℂ) ⊆ ⋃ a ∈ S, {z : ℂ | (f - Polynomial.C a).IsRoot z} := by
    rintro _ ⟨n, rfl⟩
    exact Set.mem_biUnion ⟨n,rfl⟩ (by simp [Polynomial.IsRoot])
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))) (Set.Finite.subset _ he)
  refine h.biUnion (fun a _ => Polynomial.finite_setOfPred_isRoot ?_)
  intro e
  exact hf (by rw [sub_eq_zero.mp e, Polynomial.natDegree_C])

theorem moveOne_polynomial {x : ι → ℂ} {s : Set ι} {i : ι} (y : ℕ → ι → ℂ)
    (horbit : ∀ n, PreservesOver K x (y n)) (hfix : ∀ n, Set.EqOn x (y n) s)
    (f : Polynomial ℂ) (hf : f.natDegree ≠ 0)
    (hval : ∀ n : ℕ, y n i = f.eval (n : ℂ)) :
    Transcendental (Algebra.adjoin K (x '' s)) (x i) := by
  apply moveOne y horbit hfix
  simp only [hval]
  exact infinite_polynomial_values f hf

theorem piPair_of_orbit {w : ℂ} (hp : Transcendental (algebraicClosure ℚ ℂ) piC)
    (f : ℕ → ℂ) (hf : Function.Injective f)
    (h : ∀ n, Preserves (piPair w) (piPair (f n))) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (piPair w) := by
  apply (piPair_iff _).mpr
  refine ⟨hp, IntermediateField.transcendental_adjoin_iff.mpr ?_⟩
  have e := moveOne (s := {none}) (i := some ()) (fun n => piPair (f n)) h
    (fun _ _ hj => by obtain rfl := Set.mem_singleton_iff.mp hj; rfl)
    (Set.infinite_range_of_injective hf)
  have hs : piPair w '' {none} = {piC} := Set.image_singleton
  rw [hs] at e
  exact e

end Li2Project
