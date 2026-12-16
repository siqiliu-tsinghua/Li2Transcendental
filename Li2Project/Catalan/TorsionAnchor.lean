module

public import Li2Project.Catalan.TangentKummer
public import Li2Project.Catalan.InertiaAction

/-!
Only the first two winding numbers of the tangential displacement are
visible in conjugation modulo J³. Produce a representative in the actual
profinite fundamental group by moving the endpoint to a sixth root of
unity. Both z and 1−z there are torsion, so this operation leaves every
level of both Kummer towers unchanged under our chosen automorphism.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Etale
open OAI.NumberTheory.Transcendence Curves Schanuel.Kummer Complex
open Paths Magnus

theorem exists_anchor : ∃ a : Paths.X, (a : ℂ)^3 = -1 ∧ (1 - (a : ℂ))^3 = -1 := by
  let z : ℂ := (1 + (Real.sqrt 3 : ℂ) * I) / 2
  have h : z ^ 2 - z + 1 = 0 := by
    have hr : (Real.sqrt 3 : ℂ)^2 = 3 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    unfold z
    linear_combination (Real.sqrt 3 : ℂ)^2 / 4 * I_sq - hr / 4
  have hz : z^3 = -1 := by linear_combination (z + 1) * h
  have ht : (1-z)^3 = -1 := by linear_combination (2 - z) * h
  refine ⟨⟨z, (mem_poleDomain ..).mpr ?_⟩,hz,ht⟩
  intro i
  cases i
  · intro he
    rw [he,pole_zero] at hz
    norm_num at hz
  · intro he
    rw [he,pole_one] at ht
    norm_num at ht

variable {V : Words ℂ Bool} {σ : Gal(ℂ/ℚ)}
variable {a : Paths.X}

theorem anchor_ratio (hv : ToZero V) (p : πpath x a) (i : Bool) :
    exp (logIntegral p i - V [i]) = if i then (1 - (a : ℂ)) else (a : ℂ) := by
  rw [exp_sub, exp_logIntegral, hv.exp_unit, div_inv_eq_mul]
  cases i
  · simp only [startUnit, pole_zero, x_coe, sub_zero, Bool.false_eq_true, ite_false]
    exact div_mul_cancel₀ _ (neg_ne_zero.mpr I_ne_zero)
  · simp only [startUnit, pole_one, x_coe, ite_true]
    rw [← neg_div_neg_eq, neg_sub, neg_sub, sub_neg_eq_add, div_mul_cancel₀ _ one_add_I_ne]

theorem anchor_shift (hs : KummerChoice σ) (hv : ToZero V)
    (ha : (a : ℂ)^3 = -1) (hb : (1 - (a : ℂ))^3 = -1) (p : πpath x a) (i : Bool) :
    shift σ (logIntegral p i) (logIntegral p i) = tangentShift σ V i := by
  have hf : σ (exp (logIntegral p i)) = exp (logIntegral p i) := by
    rw [exp_logIntegral, x_coe, map_div₀, map_sub, map_sub, hs.fixes_negI,
      hs.fixes_root_minus_one (by decide) ha]
    cases i <;> simp
  have hg := hv.exp_fixed hs i
  rw [tangentShift, ← sub_eq_zero, sub_eq_add_neg, ← shift_neg hg,
    ← shift_add hf (by rw [exp_neg, map_inv₀, hg]), ← sub_eq_add_neg]
  apply hs.shift_torsion (by decide : 3 * 2 ≠ 0)
  rw [pow_mul, anchor_ratio hv]
  cases i <;> simp [ha,hb]

variable [FreeLine] [ProGalois]

omit [ProGalois] in
theorem Rel.anchor_single (hs : KummerChoice σ) (hv : ToZero V)
    (ha : (a : ℂ)^3 = -1) (hb : (1 - (a : ℂ))^3 = -1)
    {p : πpath x a} {q : ProPath x a} (h : Rel σ (.of p) q) (i : Bool) :
    words (q.trans (ProPath.of p).symm) [i] = tangentShift σ V i := by
  rw [words_trans_single, words_symm_single, ← sub_eq_add_neg, h.displacement,
    anchor_shift hs hv ha hb]

theorem Rel.fixed_at_anchor (hs : KummerChoice σ) (hv : ToZero V)
    (ha : (a : ℂ)^3 = -1) (hb : (1 - (a : ℂ))^3 = -1)
    {p : πpath x a} {q : ProPath x a} (h : Rel σ (.of p) q) (v : Module₂) :
    push σ a a v = v := by
  have hf := hs.fixes_root_minus_one (by decide) ha
  rw [push_loop hs hf, h.change_zero hs hs.fixes_negI hf, h.change_one hs hs.fixes_negI hf,
    correction_zero hs, correction_one hs, h.displacement, h.displacement,
    anchor_shift hs hv ha hb, anchor_shift hs hv ha hb, hv.shift_zero hs, hv.shift_one]
  simp [radialShift]

def displacementSeries (d : ProPath x x) : Module₂ :=
  (loopChart ℤ_[2]).symm (words d) - 1

omit [ProGalois] in
theorem displacement_mem (d : ProPath x x) : displacementSeries d ∈ J ℤ_[2] := by
  apply mem_J.mpr
  rw [displacementSeries, Series.sub_apply, ← loopChart_nil, AlgEquiv.apply_symm_apply, words_nil]
  simp

omit [ProGalois] in
theorem displacement_single (d : ProPath x x) (i : Bool) :
    displacementSeries d [i] = words d [i] := by
  rw [displacementSeries, Series.sub_apply, ← loopChart_single, AlgEquiv.apply_symm_apply]
  simp

omit [ProGalois] in
theorem words_inv (p : ProPath x a) : words p.symm * words p = 1 := by
  rw [← words_trans]
  simp [words]

theorem Rel.anchor_conjugacy (hs : KummerChoice σ) (hv : ToZero V)
    (ha : (a : ℂ)^3 = -1) (hb : (1 - (a : ℂ))^3 = -1)
    {p : πpath x a} {q : ProPath x a} (h : Rel σ (.of p) q) (v : Module₂) :
    words (q.trans (ProPath.of p).symm) * push σ x x v =
      v * words (q.trans (ProPath.of p).symm) := by
  let r := ProPath.of p
  have he := h.fixed_at_anchor hs hv ha hb (words r * v * words r.symm)
  rw [push_mul σ a x a, push_mul σ x x a, push_eval h, push_eval h.symm] at he
  rw [words_trans]
  change words r.symm * words q * push σ x x v = v * (words r.symm * words q)
  calc
    _ = words r.symm * (words q * push σ x x v * words q.symm) * words q := by
      rw [mul_assoc _ _ (words q), mul_assoc _ (words q.symm), words_inv, mul_one, mul_assoc]
    _ = _ := by rw [he, ← mul_assoc, ← mul_assoc, words_inv, one_mul, mul_assoc]

/-- A genuine profinite loop representing the tangential displacement on
both root towers. Higher coordinates are immaterial to degree-two inertia. -/
theorem exists_conjugating_loop (hs : KummerChoice σ) (hv : ToZero V) :
    ∃ d : ProPath x x,
      (∀ i, words d [i] = tangentShift σ V i) ∧
      ∀ v : Module₂, words d * push σ x x v = v * words d := by
  obtain ⟨a,ha,hb⟩ := exists_anchor
  let p := positiveBasis.refPath x a
  obtain ⟨q,hq⟩ := exists_rel (σ := σ) (a := x) hs.fixes_negI
    (hs.fixes_root_minus_one (by decide) ha) (.of p)
  exact ⟨_,hq.anchor_single hs hv ha hb,hq.anchor_conjugacy hs hv ha hb⟩

theorem inertia_by_loop {d : ProPath x x}
    (hd : ∀ v : Module₂, words d * push σ x x v = v * words d) :
    push σ x x (loopChart ℤ_[2] (ell ℤ_[2])) =
      loopChart ℤ_[2] (conjugate (displacementSeries d)) := by
  let u := displacementSeries d
  let F := loopChart ℤ_[2]
  have he : F (1 + u) = words d := by simp [u,F,displacementSeries]
  have hi : F (1 - u + u^2) * words d = 1 := by
    rw [← he, ← map_mul, (inverse_formula (displacement_mem d)).2, map_one]
  rw [conjugate, map_mul, map_mul, he, mul_assoc, ← hd, ← mul_assoc, hi, one_mul]

end Li2Project.Symmetric.Etale
