module

public import Li2Project.Orbit.Relations
public import Li2Project.Orbit.PrimeAction

/-! Integration of a weight derivation to simultaneous scaling. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence Polynomial

private def eigen (n : ℕ) : ℂ := -2 * n

private theorem weight_sum_zero (D : CDer) (S : Finset ℕ) (f : ℕ → ℂ)
    (h : ∀ n, D (f n) = eigen n * f n) (hs : ∑ n ∈ S, f n = 0) :
    ∀ n ∈ S, f n = 0 := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    let g (n : ℕ) := (eigen n - eigen i) * f n
    have hd (n : ℕ) : D (eigen n) = 0 := by
      simp [eigen,D.leibniz,deriv_two]
    have hg (n : ℕ) : D (g n) = eigen n * g n := by
      simp only [g,D.leibniz,map_sub,hd,h,smul_eq_mul]
      ring
    have hz : ∑ n ∈ s, g n = 0 := by
      have e : ∑ n ∈ insert i s, g n = 0 := by
        simp only [g,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,← h,← map_sum,hs,
          map_zero,mul_zero,sub_zero]
      simpa [Finset.sum_insert hi,show g i = 0 by simp [g]] using e
    have hz' (n : ℕ) (hn : n ∈ s) : f n = 0 := by
      have hne : n ≠ i := fun e => hi (e ▸ hn)
      have he : eigen n - eigen i ≠ 0 := by
        rw [sub_ne_zero]
        exact fun e => hne (Nat.cast_injective (R := ℂ)
          (mul_left_cancel₀ (show (-2 : ℂ) ≠ 0 by norm_num) e))
      exact (mul_eq_zero.mp (ih g hg hz n hn)).resolve_left he
    rw [Finset.sum_insert hi,Finset.sum_eq_zero hz',add_zero] at hs
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl|hn
    · exact hs
    · exact hz' n hn

/-- Scaling all weights at once preserves the entire ideal of algebraic relations. -/
theorem preserves_scaling {ι : Type} (D : CDer) (x : ι → ℂ) (w : ι → ℕ)
    (hw : ∀ i, D (x i) = -2 * (w i : ℂ) * x i) (t : ℂ) :
    Preserves x (fun i => x i * t ^ w i) := by
  intro f hf
  have poly (g : MvPolynomial ι qbar) :
      ∃ p : ℂ[X], (∀ u : ℂ, p.eval u = MvPolynomial.aeval (fun i => x i * u ^ w i) g) ∧
        ∀ n, D (p.coeff n) = eigen n * p.coeff n := by
    induction g using MvPolynomial.induction_on with
    | C c =>
      refine ⟨C (c : ℂ),fun u => by rw [eval_C,MvPolynomial.aeval_C]; rfl,?_⟩
      intro n
      by_cases hn : n = 0
      · subst n; simp [eigen,D.eq_zero_qbar c.property]
      · simp [coeff_C,hn]
    | add f g ih jh =>
      obtain ⟨p,hp,hp'⟩ := ih
      obtain ⟨q,hq,hq'⟩ := jh
      exact ⟨p+q,fun u => by rw [eval_add,hp,hq,map_add],
        fun n => by rw [coeff_add,map_add,hp',hq',mul_add]⟩
    | mul_X f i ih =>
      obtain ⟨p,hp,hp'⟩ := ih
      let q := C (x i) * X ^ w i
      have hq (n : ℕ) : D (q.coeff n) = eigen n * q.coeff n := by
        unfold q
        rw [coeff_C_mul_X_pow]
        split
        · subst n; exact hw i
        · simp
      refine ⟨p*q,fun u => by simp [q,hp],?_⟩
      intro n
      rw [coeff_mul,map_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [D.leibniz,hp',hq,smul_eq_mul,smul_eq_mul,← Finset.mem_antidiagonal.mp ha]
      unfold eigen
      push_cast
      ring
  obtain ⟨p,hp,he⟩ := poly f
  have hz : ∑ n ∈ p.support, p.coeff n = 0 := by
    have h1 := hp 1
    simpa [eval_eq_sum,sum_def,hf] using h1
  rw [← hp,eval_eq_sum,sum_def]
  exact Finset.sum_eq_zero (fun n hn => by rw [weight_sum_zero D p.support _ he hz n hn,zero_mul])

end Li2Project
