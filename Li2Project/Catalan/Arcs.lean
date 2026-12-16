module

public import Li2Project.Analysis.Paths

/-!
Piecewise smooth paths from −i to i. The radius varies in (0,1) so that the
same paths can also exhibit a positive local generator of monodromy at zero.
True denotes the right semicircle, false the left semicircle.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric
open OAI.NumberTheory.Transcendence Curves
open Paths Set
open scoped unitInterval ContDiff
local notation "ι" => Complex.I

abbrev Radius := Ioo (0 : ℝ) 1
def half : Radius := ⟨1/2, by constructor <;> norm_num⟩

def tip (b : Bool) : ℂ := if b then ι else -ι

@[simp] theorem tip_true : tip true = ι := rfl
@[simp] theorem tip_false : tip false = -ι := rfl
@[simp] theorem norm_tip (b : Bool) : ‖tip b‖ = 1 := by cases b <;> simp
theorem tip_ne (b : Bool) : tip b ≠ 0 := norm_ne_zero_iff.mp (by simp)

theorem radial_mem (b : Bool) (a : ℝ) (ha : 0 < a) : tip b * a ∈ slit := by
  refine ⟨?_, mul_ne_zero (tip_ne b) (Complex.ofReal_ne_zero.mpr ha.ne')⟩
  intro _
  cases b <;> simp

def endpoint (b : Bool) : slit :=
  ⟨tip b, by simpa using radial_mem b 1 zero_lt_one⟩

def edge (b : Bool) (r : Radius) : slit := ⟨_, radial_mem b r r.property.1⟩

def scale (r : Radius) (s : ℝ) : ℝ := 1 - s + r * s

theorem scale_pos (r : Radius) (s : I) : 0 < scale r s := by
  unfold scale
  rcases eq_or_lt_of_le s.property.1 with h | h
  · simp [← h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.property.2) (mul_pos r.property.1 h)

def angle (b : Bool) : ℝ := if b then Real.pi else -Real.pi

def radial (b : Bool) (r : Radius) (s : ℝ) : ℂ := tip b * scale r s
def circle (b : Bool) (r : Radius) (s : ℝ) : ℂ :=
  -ι * r.val * Complex.exp (((angle b * s : ℝ) : ℂ) * ι)

theorem radial_smooth (b : Bool) (r : Radius) : ContDiff ℝ ∞ (radial b r) := by
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ ∞ (scale r) by unfold scale; fun_prop))

theorem circle_smooth (b : Bool) (r : Radius) : ContDiff ℝ ∞ (circle b r) := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => ((angle b * s : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul ((h.mul contDiff_const).cexp)

theorem circle_norm (b : Bool) (r : Radius) (s : ℝ) : ‖circle b r s‖ = r.val := by
  rw [circle, norm_mul, norm_mul, norm_neg, Complex.norm_I,
    Complex.norm_of_nonneg r.property.1.le, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one]

theorem circle_mem (b : Bool) (r : Radius) (s : ℝ) : circle b r s ∈ slit := by
  have hn := circle_norm b r s
  exact ⟨fun _ => (Complex.re_le_norm _).trans_lt (hn.trans_lt r.property.2),
    norm_pos_iff.mp (hn.symm ▸ r.property.1)⟩

@[simp] theorem exp_angle (b : Bool) :
    Complex.exp ((angle b : ℂ) * ι) = -1 := by
  cases b <;> simp [angle, Complex.exp_pi_mul_I, Complex.exp_neg]

def stem (b : Bool) (r : Radius) : Path (endpoint b) (edge b r) where
  toFun s := ⟨radial b r s, radial_mem b (scale r s) (scale_pos r s)⟩
  continuous_toFun := ((radial_smooth b r).continuous.comp continuous_subtype_val).subtype_mk _
  source' := Subtype.ext (by simp [radial, scale, endpoint])
  target' := Subtype.ext (by simp [radial, scale, edge])

def arc (b : Bool) (r : Radius) : Path (edge false r) (edge true r) where
  toFun s := ⟨circle b r s, circle_mem b r s⟩
  continuous_toFun := ((circle_smooth b r).continuous.comp continuous_subtype_val).subtype_mk _
  source' := Subtype.ext (by simp [circle, edge])
  target' := Subtype.ext (by simp [circle, edge])

def route (b : Bool) (r : Radius) : Path (endpoint false) (endpoint true) :=
  ((stem false r).trans (arc b r)).trans (stem true r).symm

abbrev x : X := forget (endpoint false)
abbrev y : X := forget (endpoint true)

@[simp] theorem x_coe : (x : ℂ) = -ι := rfl
@[simp] theorem y_coe : (y : ℂ) = ι := rfl

theorem endpoints_ne : x ≠ y := by
  intro h
  have e := congrArg (fun z : X => (z : ℂ).im) h
  norm_num [endpoint] at e

def project {u v : slit} (p : Path u v) : πpath (forget u) (forget v) :=
  (Path.Homotopic.Quotient.mk p).map forget

theorem project_trans {u v w : slit} (p : Path u v) (q : Path v w) :
    project (p.trans q) = (project p).trans (project q) := by
  simp only [project, ← Path.Homotopic.Quotient.mk_map]
  rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans]

theorem project_symm {u v : slit} (p : Path u v) :
    project p.symm = (project p).symm := by
  simp only [project, ← Path.Homotopic.Quotient.mk_map]
  rw [← Path.map_symm, Path.Homotopic.Quotient.mk_symm]

/-- The specified pair of actual Betti paths, with radius exactly 1/2. -/
def gamma (b : Bool) : πpath x y := project (route b half)

end Li2Project.Symmetric
