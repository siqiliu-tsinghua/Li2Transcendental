module

public import Li2Project.Orbit.Relations
public import OAI.NumberTheory.Transcendence.Arith.Galois

/-!
A relation with algebraic coefficients descends to one number field
containing i. A positive power fixes that field. Polynomial continuation
from all multiples of that power recovers the whole affine orbit.
-/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence
open MvPolynomial IntermediateField

variable {ι : Type}

theorem aeval_inclusion {K L : IntermediateField ℚ ℂ} (h : K ≤ L)
    (x : ι → ℂ) (p : MvPolynomial ι K) :
    aeval x (MvPolynomial.map (inclusion h).toRingHom p) = aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, aeval_C]; rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, map_X, hp, aeval_X, aeval_X]

theorem descent (p : MvPolynomial ι qbar) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ Complex.I ∈ K ∧
      ∃ q : MvPolynomial ι K, ∀ x : ι → ℂ, aeval x q = aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : FiniteDimensional ℚ ℚ⟮Complex.I⟯ := adjoin.finiteDimensional (by
      apply IsIntegral.of_pow (n := 2) (by decide)
      rw [Complex.I_sq]
      exact isIntegral_one.neg)
    have : FiniteDimensional ℚ ℚ⟮(a : ℂ)⟯ :=
      adjoin.finiteDimensional (mem_algebraicClosure_iff.mp a.property).isIntegral
    let K := ℚ⟮Complex.I⟯ ⊔ ℚ⟮(a : ℂ)⟯
    have hi : Complex.I ∈ K :=
      (show ℚ⟮Complex.I⟯ ≤ K from le_sup_left) (mem_adjoin_simple_self _ _)
    have ha : (a : ℂ) ∈ K :=
      (show ℚ⟮(a : ℂ)⟯ ≤ K from le_sup_right) (mem_adjoin_simple_self _ _)
    refine ⟨K, NumberField.of_module_finite ℚ _, hi, C ⟨a,ha⟩, fun x => ?_⟩
    rw [aeval_C, aeval_C]; rfl
  | add p q hp hq =>
    obtain ⟨K, _, hi, f, hf⟩ := hp
    obtain ⟨L, _, _, g, hg⟩ := hq
    have hK : K ≤ K ⊔ L := le_sup_left
    have hL : L ≤ K ⊔ L := le_sup_right
    refine ⟨K ⊔ L, inferInstance, hK hi,
      MvPolynomial.map (inclusion hK).toRingHom f + MvPolynomial.map (inclusion hL).toRingHom g,
      fun x => ?_⟩
    rw [map_add, map_add, aeval_inclusion, aeval_inclusion, hf, hg]
  | mul_X p i hp =>
    obtain ⟨K, hK, hi, f, hf⟩ := hp
    exact ⟨K, hK, hi, f * X i, fun x => by rw [map_mul, map_mul, hf, aeval_X, aeval_X]⟩

theorem power_fixes (K : IntermediateField ℚ ℂ) [NumberField K] (σ : Gal(ℂ/ℚ)) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, galRes (σ ^ (m * n)) ∈ GK K := by
  obtain ⟨m,hm,_,e⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (show (GK K).index ≠ 0 from Subgroup.index_ne_zero_of_finite) (galRes σ)
  refine ⟨m, hm, fun n => ?_⟩
  rw [map_pow, pow_mul]
  exact Subgroup.pow_mem _ e n

theorem line_polynomial {K : Type} [Field K] [Algebra K ℂ]
    (x v : ι → ℂ) (f : MvPolynomial ι K) :
    ∃ q : Polynomial ℂ, ∀ t : ℂ, q.eval t = aeval (fun i => x i + t * v i) f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C (algebraMap K ℂ a), by simp⟩
  | add f g hf hg =>
    obtain ⟨q, hq⟩ := hf
    obtain ⟨r, hr⟩ := hg
    exact ⟨q+r, fun t => by rw [Polynomial.eval_add, hq, hr, map_add]⟩
  | mul_X f i hf =>
    obtain ⟨q, hq⟩ := hf
    refine ⟨q * (Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i)), fun t => ?_⟩
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, hq, map_mul, aeval_X]

theorem preserves_line (x v : ι → ℂ)
    (h : ∀ K : IntermediateField ℚ ℂ, [NumberField K] → Complex.I ∈ K →
      ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, PreservesOver K x (fun i => x i + ((m*n : ℕ) : ℂ) * v i))
    (t : ℂ) : Preserves x (fun i => x i + t * v i) := by
  intro f hf
  obtain ⟨K,_,hi,g,hg⟩ := descent f
  obtain ⟨m,hm,hp⟩ := h K hi
  obtain ⟨q,hq⟩ := line_polynomial x v g
  have hinj : Function.Injective (fun n : ℕ => ((m*n : ℕ) : ℂ)) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.cast_injective (R := ℂ) hab)
  have he : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨n,rfl⟩
    exact (hq _).trans (hp n g ((hg x).trans hf))
  rw [← hg, ← hq, he, Polynomial.eval_zero]

end Li2Project
