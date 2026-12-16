module

public import Li2Project.Catalan.Arcs
public import Li2Project.Catalan.Series

/-!
Formula (4). Evaluate the two semicircles with continuous logarithmic lifts
of opposite signs. The radial integrals cancel. Both endpoints are ordinary
points of the same punctured line.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric
open OAI.NumberTheory.Transcendence Curves
open Paths Set
open scoped unitInterval
local notation "ι" => Complex.I

theorem A_lift {u v : slit} (p : Path u v) {c : ℂ} (hc : c ≠ 0)
    (l : I → ℂ) (hl : Continuous l) (h : ∀ s, (p s : ℂ) = c * Complex.exp (l s)) :
    A (project p) = l 1 - l 0 := by
  rw [A, project, ← Path.Homotopic.Quotient.mk_map]
  apply single_pole_log poles false _ _ hl
  intro t
  change _ = ((p t : ℂ) - poles false) / ((p 0 : ℂ) - poles false)
  rw [pole_zero, sub_zero, sub_zero, h, h, Complex.exp_sub, mul_div_mul_left _ _ hc]

theorem A_stem (b : Bool) (r : Radius) :
    A (project (stem b r)) = (Real.log r.val : ℂ) := by
  let l := fun s : I => (Real.log (scale r s) : ℂ)
  have hl : Continuous l := Complex.continuous_ofReal.comp
    ((show Continuous (fun s : I => scale r s) by unfold scale; fun_prop).log
      (fun s => (scale_pos r s).ne'))
  have he (s : I) : (stem b r s : ℂ) = tip b * Complex.exp (l s) := by
    rw [show l s = (Real.log (scale r s) : ℂ) from rfl, ← Complex.ofReal_exp,
      Real.exp_log (scale_pos r s)]
    rfl
  rw [A_lift _ (tip_ne b) l hl he]
  simp [l, scale]

theorem A_arc (b : Bool) (r : Radius) :
    A (project (arc b r)) = (angle b : ℂ) * ι := by
  have hc : -ι * (r.val : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr r.property.1.ne')
  rw [A_lift _ hc (fun s => ((angle b * (s : ℝ) : ℝ) : ℂ) * ι) (by fun_prop) (fun _ => rfl)]
  simp

theorem A_route (b : Bool) (r : Radius) :
    A (project (route b r)) = (angle b : ℂ) * ι := by
  rw [route, project_trans, project_trans, project_symm, A_trans, A_trans,
    A_symm, A_stem, A_arc, A_stem]
  ring

theorem A_gamma (b : Bool) :
    A (gamma b) = if b then tatePeriod / 2 else -(tatePeriod / 2) := by
  refine (A_route b half).trans ?_
  cases b <;> simp [angle, tatePeriod] <;> ring

theorem B_endpoints : logB ι - logB (-ι) = tatePeriod / 4 := by
  have hn : 1 - ι ≠ 0 := sub_ne_zero.mpr (by
    intro h
    have := congrArg Complex.im h
    norm_num at this)
  have ha : (1 - ι).arg < 0 := Complex.arg_neg_iff.mpr (by simp)
  have he := Complex.log_mul Complex.I_ne_zero hn (by
    rw [Complex.arg_I]
    constructor
    · linarith [Complex.neg_pi_lt_arg (1 - ι), Real.pi_pos]
    · linarith [Real.pi_pos])
  rw [show ι * (1 - ι) = 1 + ι by rw [mul_sub, Complex.I_mul_I]; ring] at he
  rw [logB, logB, sub_neg_eq_add (1 : ℂ), he, Complex.log_I, tatePeriod]
  ring

theorem B_gamma (b : Bool) : B (gamma b) = tatePeriod / 4 :=
  (integral_B (.mk (route b half))).trans B_endpoints

theorem AB_gamma (b : Bool) :
    AB (gamma b) = li2 ι - li2 (-ι) -
      (if b then tatePeriod / 2 else -(tatePeriod / 2)) * logB (-ι) := by
  have h := integral_AB (.mk (route b half))
  change AB (gamma b) = li2 ι - li2 (-ι) - logB (-ι) * A (gamma b) at h
  rw [h, A_gamma, mul_comm]

/-- The linear combination of paths in (4). -/
theorem AB_delta : AB (gamma true) + AB (gamma false) = 4 * ι * catalan := by
  rw [AB_gamma, AB_gamma, li2_I_sub_negI]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  ring

/-- Composition in the fundamental groupoid reads right-to-left as multiplication. -/
def loopZero : πpath x x := (gamma true).trans (gamma false).symm

theorem gamma_relation : loopZero.trans (gamma false) = gamma true := by
  simp [loopZero, Path.Homotopic.Quotient.trans_assoc]

@[simp] theorem A_loopZero : A loopZero = tatePeriod := by
  rw [loopZero, A_trans, A_symm, A_gamma, A_gamma]
  simp

@[simp] theorem B_loopZero : B loopZero = 0 := by
  rw [loopZero, B_trans, B_symm, B_gamma, B_gamma, add_neg_cancel]

theorem AB_loopZero : AB loopZero = -tatePeriod * logB (-ι) := by
  have h := AB_trans loopZero (gamma false)
  rw [gamma_relation, B_loopZero, mul_zero, add_zero, AB_gamma, AB_gamma] at h
  simp only [Bool.false_eq_true, ite_false, ite_true] at h
  linear_combination -h

end Li2Project.Symmetric
