module

public import Li2Project.Orbit.Imaginary
public import Li2Project.Catalan.SymmetricPaths
public import Li2Project.Conditional.Joint
public import Li2Project.Orbit.Relations

/-!
The numerical relation test for the conjugation word. Here the independence
of π, G and the prime logs is an input. This calculation is separate from
both proofs of the independence of π and G.
-/

@[expose] public noncomputable section

namespace Li2Project.Imaginary
open OAI.NumberTheory.Transcendence Complex UT3 MvPolynomial
open scoped ComplexConjugate

theorem shiftB_eq : shiftB = (Real.log 2 : ℂ)/2 := by
  have h : ‖1-I‖^2 = 2 := by
    rw [← normSq_eq_norm_sq]
    norm_num [normSq_apply]
  have he := Real.log_pow ‖1-I‖ 2
  rw [h] at he
  rw [shiftB,add_comm,add_conj,logB,neg_re,log_re,he]
  push_cast
  ring

theorem logB_I : logB I = tatePeriod/8 - (Real.log 2 : ℂ)/2 := by
  have ha : (1 - I).arg < 0 := arg_neg_iff.mpr (by simp)
  have he : conj (logB I) = logB (-I) := by
    rw [logB,logB,map_neg,← log_conj _ (ha.trans Real.pi_pos).ne]
    simp
  have hs := shiftB_eq
  rw [shiftB,he] at hs
  linear_combination Symmetric.B_endpoints/2 - hs

abbrev Inputs := Option Unit ⊕ Nat.Primes
abbrev Entries := Option (Fin 3 × Fin 3)

def entries (A : Matrix (Fin 3) (Fin 3) ℂ) : Entries → ℂ
  | none => tatePeriod
  | some (i,j) => A i j

def table (x : Inputs → ℂ) : Entries → ℂ :=
  let a := x (.inl none)
  let τ := 2 * a * I
  let b := τ/8 - x (.inr twoPrime)/2
  let l := -(a^2/48) + I*x (.inl (some ()))
  fun i => i.elim τ fun ij => period τ (τ/4) b l ij.1 ij.2

theorem table_preserves {x y : Inputs → ℂ} (h : Preserves x y) :
    Preserves (table x) (table y) := by
  let d : qbar := ⟨I,isIntegral_I ℚ⟩
  have hd : algebraMap qbar ℂ d = I := rfl
  let a : MvPolynomial Inputs qbar := X (.inl none)
  let τ := 2 * a * C d
  let b := τ*C (8⁻¹ : qbar) - X (.inr twoPrime)*C (2⁻¹ : qbar)
  let l := -(a^2 * C (48⁻¹ : qbar)) + C d * X (.inl (some ()))
  let mat := upper3 τ (τ^2) b (τ*(τ*C (4⁻¹ : qbar))) l
  let f : Entries → MvPolynomial Inputs qbar := fun i => i.elim τ fun ij => mat ij.1 ij.2
  have he (v : Inputs → ℂ) (i : Entries) : aeval v (f i) = table v i := by
    rcases i with _|⟨i,j⟩
    · simp [table,f,τ,a,hd,Option.elim,map_ofNat]
    change mat.map (aeval v) i j = table v (some (i,j))
    dsimp only [mat]
    rw [map_upper3]
    simp [table, period, a, b, l, τ, Option.elim, hd, map_ofNat, div_eq_mul_inv]
  exact h.coordinates f (he x) (he y)

def nextInput (t : ℂ) : Inputs → ℂ :=
  Sum.elim (piPair ((1-3*t/2)*catalan))
    (fun p => (1-t)*base (some p))

theorem table_next (n : ℕ) : table (nextInput n) = entries (U^n * P) := by
  have hb : base (some twoPrime) = (Real.log 2 : ℂ) := by
    change (↑(Real.log ((2 : ℕ) : ℝ)) : ℂ) = _
    rw [Nat.cast_ofNat]
  have ht : 2*piC*I = tatePeriod := rfl
  rw [power,logI,logB_I,li2_I,shiftB_eq,shiftL_eq]
  funext i
  rcases i with _|⟨i,j⟩
  · rfl
  simp only [table,entries,nextInput,piPair,Sum.elim_inl,Sum.elim_inr,
    Option.elim,ht,hb]
  congr 1 <;> ring

theorem preserves_of_pairLogs (h : AlgebraicIndependent qbar pairLogs) (n : ℕ) :
    Preserves (entries P) (entries (U^n * P)) := by
  have hn : Preserves pairLogs (nextInput n) := by
    intro f hf
    rw [h.eq_zero_of_aeval_eq_zero f hf,map_zero]
  have he : table pairLogs = entries P := by
    have h0 := table_next 0
    rw [Nat.cast_zero,show nextInput 0 = pairLogs by simp [nextInput,pairLogs],
      pow_zero,one_mul] at h0
    exact h0
  rw [← he,← table_next]
  exact table_preserves hn

end Li2Project.Imaginary
