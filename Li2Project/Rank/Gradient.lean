module

public import Li2Project.Rank.Directions
public import Li2Project.Rank.Normalization
public import Li2Project.Conditional.Rational

/-! With π fixed but prime logarithms allowed to vary, the derivative
table has one block of logarithms and one block of rational symbols.
No dilogarithm appears in this relative table. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence IntermediateField

abbrev GradientIndex := Nat.Primes ⊕ PrimePair

def slopeRat (b : Bool) (q : ℚ) : ℂ := if b then star (logB q) else logB q

def gradient (b : Bool) (q : ℚ) : GradientIndex → ℂ :=
  Sum.elim (fun p => (vp p q : ℂ) * slopeRat b q) (fun u => (liSymbol q u : ℂ))

def absoluteGradient (b : Bool) (q : ℚ) (j : Option GradientIndex) : ℂ :=
  j.elim (ratValue b q) (gradient b q)

theorem PrimeAction.gradient {p : Nat.Primes} {D : CDer} (hd : PrimeAction p D)
    (b : Bool) (q : ℚ) : D (ratValue b q) = Li2Project.gradient b q (.inl p) := by
  by_cases h : vp p q = 0
  · have he : D (ratValue b q) = 0 :=
      not_not.mp (fun hn => (hd.ratValue_ne_zero_iff b q).mp hn h)
    simp [Li2Project.gradient,he,h]
  have h0 : q ≠ 0 := fun e => h (by simp [e,vp])
  have h1 : q ≠ 1 := fun e => h (by simp [e,vp])
  exact hd.ratValue_eq b h0 h1

namespace Rank

variable {ι : Type*} {q : ι → ℚ} {b : ι → Bool} {F K : IntermediateField qbar ℂ}

theorem gradient_of_symbols
    (a : SymbolFamily (fun i => ratValue (b i) (q i)) (liSymbol ∘ q) Li2Project.logField K)
    (act : ∀ p, ∃ E : CDer, PrimeAction p E ∧ F ≤ E.constField) (hle : F ≤ K) :
    LinearFamily ℂ (fun i => ratValue (b i) (q i)) (fun i => gradient (b i) (q i)) piField F := by
  choose E he hc using act
  apply LinearFamily.of_directions
  · intro D hd
    obtain ⟨g,hg⟩ := subtract_prime_directions E (fun p => (he p).1)
      (piField_le_constField.mp hd)
    obtain ⟨L,hL⟩ := a.factor _ (logField_le_constField.mpr hg)
    obtain ⟨f,hf⟩ := SymbolFamily.extend L
    let u : (GradientIndex → ℂ) →ₗ[ℂ] (Nat.Primes → ℂ) :=
      LinearMap.pi fun p => LinearMap.proj (.inl p)
    let w : (GradientIndex → ℂ) →ₗ[ℂ] (PrimePair → ℂ) :=
      LinearMap.pi fun r => LinearMap.proj (.inr r)
    refine ⟨f.comp w + g.comp u, fun i => ?_⟩
    have e := hL i
    rw [Derivation.sub_apply, CDer.combine_apply, ← hf] at e
    rw [sub_eq_iff_eq_add.mp e, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    exact congrArg (_ + ·) (congrArg g (funext fun p => (he p).gradient _ _))
  · rintro (p | r)
    · exact ⟨E p,hc p,fun i => (he p).gradient _ _⟩
    obtain ⟨D,hD,h⟩ := a.realize ((Algebra.linearMap ℚ ℂ).comp (LinearMap.proj r))
    exact ⟨D,hle.trans hD,h⟩

theorem absoluteGradient_of_weight
    (a : LinearFamily ℂ (fun i => ratValue (b i) (q i)) (fun i => gradient (b i) (q i)) piField F)
    {W : CDer} (hw : WeightAction W) :
    LinearFamily ℂ (fun i => ratValue (b i) (q i)) (fun i => absoluteGradient (b i) (q i)) ⊥ ⊥ := by
  apply a.with_weight ((-4 : ℂ)⁻¹ • W)
  · simp only [Derivation.smul_apply, smul_eq_mul, hw.1]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) piC_ne_zero)
  · intro i
    have h := hw.2.2 (q i : ℂ) (qbar.algebraMap_mem (q i))
    rw [Derivation.smul_apply, smul_eq_mul, ratValue]
    split
    · rw [h.2, inv_mul_cancel_left₀ (by norm_num)]
    · rw [h.1, inv_mul_cancel_left₀ (by norm_num)]

end Rank
end Li2Project
