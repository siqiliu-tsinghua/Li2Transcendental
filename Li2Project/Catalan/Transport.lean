module

public import Li2Project.Catalan.TangentFibres
public import Li2Project.Catalan.Shear

/-!
Galois transport in the integral γ₋ basis. Skew is the only degree-two
direction. We compute both parameters of the action and the odd coefficient
of the displacement of Δ for the same automorphism.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Etale
open OAI.NumberTheory.Transcendence Curves
open Paths Magnus

variable [FreeLine] [ProGalois] {σ : Gal(ℂ/ℚ)}

def prefixBetti : Module₂ := positiveBasis.betti ℤ_[2] 2 (gamma false)

def baseShift (σ : Gal(ℂ/ℚ)) : ℤ_[2] :=
  push σ x y prefixBetti [false,true] - prefixBetti [false,true]

def coefficient (σ : Gal(ℂ/ℚ)) : ℤ_[2] := 2 * baseShift σ + radialShift σ

def action (σ : Gal(ℂ/ℚ)) : Module₂ →ₗ[ℤ_[2]] Module₂ :=
  (bettiChart ℤ_[2]).symm.toLinearMap.comp
    ((push σ x y).comp (bettiChart ℤ_[2]).toLinearMap)

theorem action_spec (σ : Gal(ℂ/ℚ)) (v : Module₂) :
    bettiChart ℤ_[2] (action σ v) = push σ x y (bettiChart ℤ_[2] v) :=
  LinearEquiv.apply_symm_apply _ _

theorem base_sub (hs : KummerChoice σ) :
    push σ x y prefixBetti - prefixBetti = baseShift σ • skew ℤ_[2] := by
  obtain ⟨q,hq⟩ := exists_rel (σ := σ) (a := x) (b := y)
    hs.fixes_negI hs.fixes_I (.of (gamma false))
  have e := words_diff (hq.gamma_single hs)
  rw [← push_eval hq] at e
  simpa only [baseShift, prefixBetti, words, PathBasis.proBetti_of] using e

theorem prefix_loop {q : ProPath x y} (h : Rel σ (.of (gamma false)) q)
    (hs : KummerChoice σ) :
    words (q.trans (ProPath.of (gamma false)).symm) - 1 = baseShift σ • skew ℤ_[2] := by
  let p := ProPath.of (gamma false)
  have he : words (q.trans p.symm) - 1 = words q - words p := by
    have e := h.gamma_mem hs
    have f := mul_pure (words_nil p) e
    conv_lhs => rw [← f]
    rw [mul_sub, mul_one, ← words_trans, ProPath.trans_assoc, ProPath.symm_trans,
      ProPath.trans_refl]
  rw [he, ← push_eval h]
  simp only [p, words, PathBasis.proBetti_of]
  exact base_sub hs

omit [FreeLine] [ProGalois] in
theorem pure_right {v : Module₂} (hv : v ∈ J ℤ_[2] ^ 2) (u : Module₂) :
    v * u = u [] • v := by
  have h := J_sq_mul hv (v := u - u [] • (1 : Module₂)) (mem_J.mpr (by simp))
  rwa [mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at h

theorem action_eq (hs : KummerChoice σ) :
    action σ = shear (baseShift σ) (radialShift σ) := by
  apply LinearMap.ext
  intro v
  apply (bettiChart ℤ_[2]).injective
  have hb : prefixBetti [] = 1 := positiveBasis.betti_nil _
  have hg : push σ x y prefixBetti = baseShift σ • skew ℤ_[2] + prefixBetti :=
    eq_add_of_sub_eq (base_sub hs)
  rw [action_spec, shear_apply, map_add (bettiChart ℤ_[2]),
    bettiChart_sq ℤ_[2] (skew_mem _), bettiChart_apply, push_mul σ x x y,
    push_at_x hs, loopChart_single]
  change push σ x y prefixBetti * _ = _
  rw [hg, add_mul, pure_right (skew_mem _), Series.add_apply, loopChart_nil,
    (mem_J_sq.mp (skew_mem _)).1, add_zero, mul_add, mul_pure hb (skew_mem _),
    smul_smul, offset, add_smul]
  change _ = prefixBetti * loopChart ℤ_[2] v + _
  abel

theorem action_fixed (hs : KummerChoice σ) {v : Module₂} (hv : v ∈ J ℤ_[2] ^ 2) :
    action σ v = v := by rw [action_eq hs]; exact shear_fixed _ _ hv

/-- The normalized image of the loop at 0 for any representative of d
having the measured second winding number. -/
theorem inertia_conjugate (hs : KummerChoice σ) {u : Module₂}
    (hu : u ∈ J ℤ_[2]) (hv : u [true] = radialShift σ) :
    push σ x x (loopChart ℤ_[2] (ell ℤ_[2])) =
      loopChart ℤ_[2] (conjugate u) := by
  rw [push_at_x hs, loopChart_single, eq_add_of_sub_eq (conjugate_sub hu), hv,
    map_add, loopChart_sq _ (skew_mem _)]
  simp [ell, add_comm]

theorem action_transport (hs : KummerChoice σ) {u : Module₂}
    (he : push σ x x (loopChart ℤ_[2] (ell ℤ_[2])) = loopChart ℤ_[2] (conjugate u)) :
    action σ (Δ ℤ_[2]) = (1 + baseShift σ • skew ℤ_[2]) * (1 + conjugate u) := by
  apply (bettiChart ℤ_[2]).injective
  rw [action_spec, bettiChart_apply, Δ, map_add, map_one, push_mul σ x x y,
    map_add, push_one, he, bettiChart_apply, map_mul,
    map_add, map_one, loopChart_sq _ (skew_mem _), map_add, map_one, ← mul_assoc]
  change push σ x y prefixBetti * _ = prefixBetti * _ * _
  have hb : prefixBetti [] = 1 := positiveBasis.betti_nil _
  rw [mul_add prefixBetti, mul_one, mul_pure hb (skew_mem _),
    eq_add_of_sub_eq (base_sub hs), add_comm _ prefixBetti]

theorem action_parity (hs : KummerChoice σ) :
    let S := action σ (Δ ℤ_[2]) - Δ ℤ_[2]
    S = coefficient σ • skew ℤ_[2] ∧ S ∈ J ℤ_[2] ^ 2 ∧
      PadicInt.toZModPow 1 (coefficient σ) = 1 ∧ coefficient σ ≠ 0 ∧
      action σ S - S = 0 ∧
      ∀ n : ℕ, (action σ)^[n] (Δ ℤ_[2]) = Δ ℤ_[2] + n • S := by
  obtain ⟨V,hV⟩ := exists_toZero
  obtain ⟨d,hw,hd⟩ := exists_conjugating_loop hs hV
  have hv : PadicInt.toZModPow 1 (displacementSeries d [true]) = 1 := by
    rw [displacement_single]
    exact KummerCover.odd_of_exchange (KummerCover.exchanges_sheets hs hV hw)
  obtain ⟨_, hm, ho, hn, hf, hi⟩ := magnus_parity_of_transport (action σ)
    (skew_mem (baseShift σ)) (displacement_mem d) hv
    (action_transport hs (inertia_by_loop hd)) (fun _ => action_fixed hs)
  have h : action σ (Δ ℤ_[2]) - Δ ℤ_[2] = coefficient σ • skew ℤ_[2] := by
    rw [action_eq hs, shear_delta]; rfl
  rw [h, skew_01] at ho hn
  exact ⟨h, hm, ho, hn, hf, hi⟩

theorem coefficient_ne (hs : KummerChoice σ) : coefficient σ ≠ 0 :=
  (action_parity hs).2.2.2.1

theorem action_iterate (hs : KummerChoice σ) (n : ℕ) :
    (action σ)^[n] (Δ ℤ_[2]) = Δ ℤ_[2] + n • (coefficient σ • skew ℤ_[2]) := by
  rw [(action_parity hs).2.2.2.2.2 n, (action_parity hs).1]

end Li2Project.Symmetric.Etale
