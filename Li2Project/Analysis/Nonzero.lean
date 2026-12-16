module

public import Li2Project.Analysis.Integral

/-! Positivity of a real linear functional on the entire square rules out cancellation. -/

public noncomputable section

namespace Li2Project
open Set
open scoped ComplexConjugate

variable {z : ℂ}

theorem core_conj (z : ℂ) : core (conj z) = conj (core z) := by
  simp only [core, inner, kernel, ← intervalIntegral.intervalIntegral_conj, map_div₀,
    map_sub, map_one, map_mul, Complex.conj_ofReal]

theorem core_real_im (x : ℝ) : (core x).im = 0 := by
  have h := congrArg Complex.im (core_conj x)
  simp only [Complex.conj_ofReal, Complex.conj_im] at h
  linarith

theorem OffCut.conj (hz : OffCut z) : OffCut (conj z) := by
  intro h
  exact hz (by simpa using h)

theorem li2_conj_off_cut (hz : OffCut z) : li2 (conj z) = conj (li2 z) := by
  rw [li2_eq_core hz.conj, li2_eq_core hz, core_conj]

theorem upper_off_cut (hz : OffCut z) : upper z = li2 z := by
  change conj (li2 (conj z)) = _
  rw [li2_conj_off_cut hz, starRingEnd_self_apply]

theorem kernel_im (z : ℂ) (s t : ℝ) :
    (kernel z s t).im = z.im / Complex.normSq (1 - (s : ℂ) * t * z) := by
  rw [kernel, Complex.div_im, ← sub_div]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem kernel_positive_functional (h : OffCut z) (hne : z ≠ 0) :
    ∃ f : ℂ →L[ℝ] ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 < f (kernel z s t) := by
  by_cases him : z.im = 0
  · refine ⟨z.re • Complex.reCLM, fun s hs t ht => ?_⟩
    have hre : z.re ≠ 0 := fun e => hne (Complex.ext e him)
    have hd : 0 < (1 - (s : ℂ) * t * z).re := by
      simpa [Complex.mul_re, sub_pos] using
        (h.scale (unit_mul_mem hs ht)) (by simp [Complex.mul_im, him])
    change 0 < z.re * (kernel z s t).re
    rw [kernel, Complex.div_re, him, zero_mul, zero_div, add_zero, ← mul_div_assoc, ← mul_assoc]
    exact div_pos (mul_pos (mul_self_pos.mpr hre) hd)
      (Complex.normSq_pos.mpr (denom_ne_zero h hs ht))
  · refine ⟨z.im • Complex.imCLM, fun s hs t ht => ?_⟩
    change 0 < z.im * (kernel z s t).im
    rw [kernel_im, ← mul_div_assoc]
    exact div_pos (mul_self_pos.mpr him) (Complex.normSq_pos.mpr (denom_ne_zero h hs ht))

theorem integral_functional_pos (f : ℂ →L[ℝ] ℝ) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc 0 1)) (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < f (g t)) :
    0 < f (∫ t in (0 : ℝ)..1, g t) := by
  rw [← f.intervalIntegral_comp_comm (hg.intervalIntegrable_of_Icc zero_le_one)]
  exact intervalIntegral.integral_pos zero_lt_one (f.continuous.comp_continuousOn hg)
    (fun x hx => (hp x (Ioc_subset_Icc_self hx)).le)
    ⟨0, left_mem_Icc.mpr zero_le_one, hp 0 (left_mem_Icc.mpr zero_le_one)⟩

theorem core_ne_zero (h : OffCut z) (hne : z ≠ 0) : core z ≠ 0 := by
  obtain ⟨f, hf⟩ := kernel_positive_functional h hne
  have hp : 0 < f (core z) :=
    integral_functional_pos f (continuousOn_inner h)
      (fun s hs => integral_functional_pos f (continuousOn_kernel h hs) (hf s hs))
  intro e
  rw [e, map_zero] at hp
  exact (lt_irrefl _ hp)

theorem li2_on_cut_im {x : ℝ} (hx : 1 < x) :
    (li2 x).im = -(Real.pi * Real.log x) := by
  rw [li2_on_cut hx, ← Complex.ofReal_inv]
  simp [piC, ← Complex.ofReal_pow, -Complex.ofReal_inv, core_real_im]

theorem upper_on_cut {x : ℝ} (hx : 1 < x) :
    upper x = piC ^ 2 / 3 - (Real.log x : ℂ) ^ 2 / 2 - core (x : ℂ)⁻¹ +
      Complex.I * piC * Real.log x := by
  change conj (li2 (conj (x : ℂ))) = _
  rw [Complex.conj_ofReal, li2_on_cut hx]
  simp [piC, ← core_conj, map_ofNat]

theorem jump_on_cut {x : ℝ} (hx : 1 < x) :
    upper x - li2 x = 2 * piC * Complex.I * Real.log x := by
  rw [upper_on_cut hx, li2_on_cut hx]
  ring

theorem cases_cut (z : ℂ) :
    OffCut z ∨ z = 1 ∨ ∃ x : ℝ, 1 < x ∧ z = x := by
  by_cases h : OffCut z
  · exact Or.inl h
  unfold OffCut at h
  push Not at h
  rcases h.2.eq_or_lt with he | ht
  · exact Or.inr (Or.inl (Complex.ext he.symm h.1))
  · exact Or.inr (Or.inr ⟨z.re, ht, Complex.ext rfl h.1⟩)

theorem piC_ne_zero : piC ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

theorem li2_ne_zero (hne : z ≠ 0) : li2 z ≠ 0 := by
  rcases cases_cut z with h | rfl | ⟨x, hx, rfl⟩
  · rw [li2_eq_core h]
    exact core_ne_zero h hne
  · rw [li2_one]
    exact div_ne_zero (pow_ne_zero _ piC_ne_zero) (by norm_num)
  · intro e
    have hi := li2_on_cut_im hx
    rw [e, Complex.zero_im] at hi
    exact (neg_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero (Real.log_pos hx).ne')) hi.symm

@[simp] theorem li2_eq_zero_iff : li2 z = 0 ↔ z = 0 :=
  ⟨fun h => by_contra fun hn => li2_ne_zero hn h, fun h => h.symm ▸ li2_zero⟩

end Li2Project
