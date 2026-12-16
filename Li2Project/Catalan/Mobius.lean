module

public import Li2Project.Catalan.Winding

/-!
Two rational symmetries of ℙ¹ minus {0,1,∞}. Their actions on first
homology determine their action on the commutator. Both commute with
the actual finite-cover Galois transport.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Etale
open OAI.NumberTheory.Transcendence Curves Schanuel.Kummer Complex
open Paths Magnus

theorem ne_zero (a : Paths.X) : (a : ℂ) ≠ 0 := ne_pole _ a false
theorem ne_one (a : Paths.X) : (a : ℂ) ≠ 1 := ne_pole _ a true

def reflect : C(Paths.X, Paths.X) where
  toFun a := ⟨1 - (a : ℂ), (mem_poleDomain ..).mpr (by
    intro i
    cases i
    · exact sub_ne_zero.mpr (ne_one a).symm
    · intro h
      rw [pole_one] at h
      apply ne_zero a
      linear_combination -h)⟩
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _

def invert : C(Paths.X, Paths.X) where
  toFun a := ⟨(a : ℂ)⁻¹, (mem_poleDomain ..).mpr (by
    intro i
    cases i
    · exact inv_ne_zero (ne_zero a)
    · intro h
      rw [pole_one] at h
      exact ne_one a (inv_eq_one.mp h))⟩
  continuous_toFun := (continuous_subtype_val.inv₀ ne_zero).subtype_mk _

@[simp] theorem reflect_coe (a : Paths.X) : (reflect a : ℂ) = 1 - (a : ℂ) := rfl
@[simp] theorem invert_coe (a : Paths.X) : (invert a : ℂ) = (a : ℂ)⁻¹ := rfl

theorem invert_x : invert x = y := by
  apply Subtype.ext
  rw [invert_coe, x_coe, y_coe, inv_neg, inv_I, neg_neg]

theorem t_unit : IsUnit line.t := by
  simpa only [unit, poleUnit_val, points_zero, map_zero, sub_zero] using unit_isUnit false

theorem t_sub_unit : IsUnit (line.t - 1) := by
  simpa only [unit, poleUnit_val, points_one, map_one] using unit_isUnit true

theorem selfMap (u : RingX) (hu : IsUnit u) (hv : IsUnit (u - 1)) :
    ∃ φ : RingX →ₐ[ℚ] RingX, φ line.t = u := by
  have e : ∀ i, IsUnit (u - algebraMap ℚ RingX (points i)) := by
    intro i
    cases i <;> simp [hu, hv]
  let s := polePt points (algebraMap ℚ RingX) u e
  exact ⟨⟨s.toRingHom, s.commutes⟩, polePt_t points _ _ e⟩

variable {a b : Paths.X} {σ : Gal(ℂ/ℚ)}

theorem Rel.reflect {p q : ProPath a b} (h : Rel σ p q) :
    Rel σ (p.map reflect) (q.map reflect) := by
  obtain ⟨φ, he⟩ := selfMap (1 - line.t)
    (by simpa only [neg_sub] using t_sub_unit.neg)
    (by simpa only [sub_right_comm, sub_self, zero_sub] using t_unit.neg)
  apply h.map _ φ
  intro z
  rw [he, chart_t, reflect_coe, map_sub, map_one, chart_t]

theorem Rel.invert {p q : ProPath a b} (h : Rel σ p q) :
    Rel σ (p.map invert) (q.map invert) := by
  let v : RingX := ↑(t_unit.unit⁻¹)
  have hv : v * line.t = 1 := t_unit.unit.inv_val
  have hu : IsUnit v := (t_unit.unit⁻¹).isUnit
  have he : v - 1 = v * (1 - line.t) := by rw [mul_sub, mul_one, hv]
  obtain ⟨φ, hφ⟩ := selfMap v hu (he.symm ▸ hu.mul (by simpa using t_sub_unit.neg))
  apply h.map _ φ
  intro z
  rw [hφ, chart_t, invert_coe]
  have hm := congrArg (chart z) hv
  rw [map_mul, chart_t, map_one] at hm
  exact (eq_inv_of_mul_eq_one_left hm).symm

theorem log_reflect (p : πpath a b) (i : Bool) :
    logIntegral (p.map reflect) i = logIntegral p (!i) := by
  induction p using Quotient.inductionOn with
  | _ p =>
  change logIntegral ((Path.Homotopic.Quotient.mk p).map reflect) i =
    logIntegral (.mk p) (!i)
  rw [← Path.Homotopic.Quotient.mk_map, logIntegral, single_pole_log _ _ _ (liftLog p (!i))
    (continuous_liftLog _ _) (by
      intro t
      rw [liftLog_zero, sub_zero, exp_liftLog]
      change _ = ((reflect (p t) : ℂ) - poles i) / ((reflect (p 0) : ℂ) - poles i)
      rw [← neg_div_neg_eq]
      cases i <;> simp [neg_sub])]
  rw [liftLog_zero, sub_zero, liftLog_one]

theorem log_invert (p : πpath a b) (i : Bool) :
    logIntegral (p.map invert) i =
      (if i then logIntegral p true else 0) - logIntegral p false := by
  induction p using Quotient.inductionOn with
  | _ p =>
  let l := fun t => (if i then liftLog p true t else 0) - liftLog p false t
  have hc : Continuous l := by cases i <;> simp [l] <;> fun_prop
  change logIntegral ((Path.Homotopic.Quotient.mk p).map invert) i =
    (if i then logIntegral (.mk p) true else 0) - logIntegral (.mk p) false
  rw [← Path.Homotopic.Quotient.mk_map, logIntegral, single_pole_log _ _ _ l hc]
  · simp [l]
  intro t
  change _ = ((invert (p t) : ℂ) - poles i) / ((invert (p 0) : ℂ) - poles i)
  have h₀ := ne_zero (p 0)
  have h₁ := ne_zero (p t)
  have h₂ := sub_ne_zero.mpr (ne_one (p 0))
  have h₃ := sub_ne_zero.mpr (ne_one (p 0)).symm
  cases i
  · simp [l, exp_neg, exp_liftLog, div_eq_mul_inv, mul_comm]
  · simp only [l, ite_true, liftLog_zero, sub_zero, exp_sub, exp_liftLog, pole_one, pole_zero,
      invert_coe]
    rw [show (p 0 : ℂ)⁻¹ - 1 = (1 - p 0) / (p 0 : ℂ) by field_simp]
    field_simp
    ring

def radialShift (σ : Gal(ℂ/ℚ)) := shift σ (logB (-I)) (logB (-I))

theorem shift_reflect (h : KummerChoice σ) (p : πpath x (reflect x)) :
    shift σ (logIntegral p false) (logIntegral p false) = -radialShift σ := by
  have he : exp (logIntegral p false) = (1 + I) / (-I) := by
    rw [exp_logIntegral, reflect_coe, pole_zero, sub_zero, sub_zero, x_coe, sub_neg_eq_add]
  have hf : exp (logB (-I)) = (1 + I)⁻¹ := by
    rw [logB, sub_neg_eq_add, exp_neg, exp_log one_add_I_ne]
  rw [radialShift, eq_neg_iff_add_eq_zero, ← shift_add
    (by rw [he, map_div₀, map_add, map_one, h.fixes_I, h.fixes_negI])
    (by rw [hf, map_inv₀, map_add, map_one, h.fixes_I])]
  apply h.shift_torsion (by decide : 4 ≠ 0)
  rw [exp_add, he, hf, div_mul_eq_mul_div, mul_inv_cancel₀ one_add_I_ne, one_div, inv_neg,
    inv_I, neg_neg, show 4 = 2 * 2 by rfl, pow_mul, I_sq]
  norm_num

variable [FreeLine]

theorem betti_reflect (p : πpath a a) (i : Bool) :
    positiveBasis.betti ℤ_[2] 2 (p.map reflect) [i] =
      positiveBasis.betti ℤ_[2] 2 p [!i] := by
  have h := log_reflect p i
  rw [logIntegral, logIntegral, integral_loop _ _ 2 (by decide),
    integral_loop _ _ 2 (by decide)] at h
  have hz : positiveBasis.betti ℤ 2 (p.map reflect) [i] =
      positiveBasis.betti ℤ 2 p [!i] := by exact_mod_cast mul_left_cancel₀ tatePeriod_ne_zero h
  simp only [← positiveBasis.map_betti (Int.castRingHom ℤ_[2]), Series.map_apply, hz]

theorem betti_invert (p : πpath a a) (i : Bool) :
    positiveBasis.betti ℤ_[2] 2 (p.map invert) [i] =
      (if i then positiveBasis.betti ℤ_[2] 2 p [true] else 0) -
        positiveBasis.betti ℤ_[2] 2 p [false] := by
  have h := log_invert p i
  simp only [logIntegral, fun q j => integral_loop q j 2 (by decide)] at h
  have hz : positiveBasis.betti ℤ 2 (p.map invert) [i] =
      (if i then positiveBasis.betti ℤ 2 p [true] else 0) - positiveBasis.betti ℤ 2 p [false] := by
    have hz' : (positiveBasis.betti ℤ 2 (p.map invert) [i] : ℂ) =
        (if i then (positiveBasis.betti ℤ 2 p [true] : ℂ) else 0) -
          (positiveBasis.betti ℤ 2 p [false] : ℂ) := by
      apply mul_left_cancel₀ tatePeriod_ne_zero
      rw [h, mul_sub, mul_ite, mul_zero]
    cases i <;> simp at hz' ⊢ <;> exact_mod_cast hz'
  simp only [← positiveBasis.map_betti (Int.castRingHom ℤ_[2]), Series.map_apply, hz,
    map_sub, apply_ite (Int.castRingHom ℤ_[2]), map_zero]

def induced (f : C(Paths.X, Paths.X)) (a : Paths.X) : M ℤ_[2] →ₗ[ℤ_[2]] M ℤ_[2] :=
  positiveBasis.push ℤ_[2] 2 positiveBasis f a a

theorem induced_words (f : C(Paths.X, Paths.X)) (p : ProPath a a) :
    induced f a (words p) = words (p.map f) := by
  rw [induced, ← PathBasis.proPush_ofContinuousMap, words, PathBasis.proPush_proBetti]
  rfl

theorem induced_nil (f : C(Paths.X, Paths.X)) (a : Paths.X) (v : M ℤ_[2]) :
    induced f a v [] = v [] := by
  rw [← Series.aug_apply, ← Series.aug_apply, induced, PathBasis.aug_push]

theorem induced_mul (f : C(Paths.X, Paths.X)) (a : Paths.X) (v w : M ℤ_[2]) :
    induced f a (v * w) = induced f a v * induced f a w :=
  positiveBasis.push_mul ..

theorem induced_X (f : C(Paths.X, Paths.X)) (a : Paths.X) (i : Bool) :
    induced f a (Series.X i) =
      positiveBasis.betti ℤ_[2] 2 ((positiveBasis.gen a i).map f) - 1 := by
  have h : induced f a 1 = 1 := by
    rw [induced, ← PathBasis.proPush_ofContinuousMap, PathBasis.proPush_one]
  rw [← positiveBasis.push_betti]
  change _ = induced f a _ - _
  rw [PathBasis.betti_gen, map_add, h, add_sub_cancel_left]

theorem induced_reflect (a : Paths.X) (i j : Bool) :
    induced reflect a (Series.X i) [j] = (Series.X i : M ℤ_[2]) [!j] := by
  rw [induced_X, Series.sub_apply, betti_reflect, PathBasis.betti_gen]
  simp

theorem induced_invert (a : Paths.X) (i j : Bool) :
    induced invert a (Series.X i) [j] =
      (if j then (Series.X i : M ℤ_[2]) [true] else 0) - (Series.X i : M ℤ_[2]) [false] := by
  rw [induced_X, Series.sub_apply, betti_invert, PathBasis.betti_gen]
  simp

end Li2Project.Symmetric.Etale
