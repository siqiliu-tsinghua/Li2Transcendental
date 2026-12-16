module

public import Li2Project.Analysis.Derivative
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Pole

/-!
Ordinary paths on ℂ ∖ {0,1}. The second pole form in the OAI alphabet is
dz/(z−1), hence the minus sign on the word 01. The primitive argument below
uses homotopy classes on the off-cut domain and then maps them to the full
punctured line. It places no branch restriction on log z.
-/

@[expose] public noncomputable section

namespace Li2Project.Paths
open OAI.NumberTheory.Transcendence
open Analytic Curves Set

def poles : Bool ↪ ℂ where
  toFun b := if b then 1 else 0
  inj' := by intro i j; cases i <;> cases j <;> simp

@[simp] theorem pole_zero : poles false = 0 := rfl
@[simp] theorem pole_one : poles true = 1 := rfl

abbrev X := poleDomain poles

def slit : Set ℂ := {z | OffCut z ∧ z ≠ 0}

instance : IsAnalyticCurve slit :=
  .of_isOpen (isOpen_offCut.inter isOpen_ne)

def forget : C(slit, X) where
  toFun z := ⟨z, (mem_poleDomain ..).mpr (by
    intro b
    cases b
    · exact z.property.2
    · exact z.property.1.ne_one)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

@[simp] theorem forget_coe (z : slit) : (forget z : ℂ) = z := rfl

theorem hol_forget (z : slit) : HolAt forget z :=
  regAt_subtype.mpr regAt_subtype_val

variable {x y : X}

def A (γ : πpath x y) : ℂ := iteratedIntegral γ [poleForm poles false]

def B (γ : πpath x y) : ℂ := -iteratedIntegral γ [poleForm poles true]

def AB (γ : πpath x y) : ℂ :=
  -iteratedIntegral γ [poleForm poles false, poleForm poles true]

theorem A_trans {z : X} (γ : πpath x y) (δ : πpath y z) :
    A (γ.trans δ) = A γ + A δ := single_trans ..

theorem B_trans {z : X} (γ : πpath x y) (δ : πpath y z) :
    B (γ.trans δ) = B γ + B δ := by
  rw [B, B, B, single_trans, neg_add]

@[simp] theorem A_refl (x : X) : A (.refl x) = 0 := by simp [A]

@[simp] theorem B_refl (x : X) : B (.refl x) = 0 := by simp [B]

@[simp] theorem AB_refl (x : X) : AB (.refl x) = 0 := by simp [AB]

@[simp] theorem A_symm (γ : πpath x y) : A γ.symm = -A γ := by
  rw [← add_eq_zero_iff_eq_neg, ← A_trans]
  simp

@[simp] theorem B_symm (γ : πpath x y) : B γ.symm = -B γ := by
  rw [← add_eq_zero_iff_eq_neg, ← B_trans]
  simp

theorem exp_A (γ : πpath x y) : Complex.exp (A γ) = (y : ℂ) / x := by
  simpa [A] using exp_single_pole poles false γ

theorem exp_neg_B (γ : πpath x y) : Complex.exp (-B γ) = (1 - (y : ℂ)) / (1 - (x : ℂ)) := by
  rw [B, neg_neg, exp_single_pole, pole_one, ← neg_sub 1 (y : ℂ), ← neg_sub 1 (x : ℂ),
    neg_div_neg_eq]

theorem AB_trans {z : X} (γ : πpath x y) (δ : πpath y z) :
    AB (γ.trans δ) = AB γ + A δ * B γ + AB δ := by
  rw [AB, AB, AB, A, B, iteratedIntegral_trans]
  simp [Series.sum_splits_cons]
  ring

section
variable {u v : slit}

theorem integral_true (γ : πpath u v) :
    iteratedIntegral (γ.map forget) [poleForm poles true] = logB u - logB v := by
  revert v
  apply PathFn.unique_all
  · change iteratedIntegral (.refl (forget u)) _ = _
    simp
  intro v γ
  have d := (pathDeriv_of_hol (fun z : slit => (z : ℂ)) (fun _ => regAt_subtype_val) γ).chain
    ((((hasDerivAt_id' (v : ℂ)).const_sub 1).clog (offCut_iff.mp v.property.1)).neg)
  refine ⟨_, (single_deriv ..).map (hol_forget _),
    ((HasPathDerivAt.const γ (logB u)).sub d).congr ?_⟩
  rintro p t rfl hp
  rw [poleForm_eval _ _ ((hol_forget _).comp hp), OneForm.d_eval _ _ hp]
  simp only [pole_one, Function.comp_apply, forget_coe, Function.comp_def]
  rw [← neg_sub (1 : ℂ) (p t), div_neg]
  ring

theorem integral_B (γ : πpath u v) :
    B (γ.map forget) = logB v - logB u := by
  rw [B, integral_true, neg_sub]

theorem integral_false_true (γ : πpath u v) :
    iteratedIntegral (γ.map forget) [poleForm poles false, poleForm poles true] =
      li2 u - li2 v + logB u * A (γ.map forget) := by
  unfold A
  revert v
  apply PathFn.unique_all
  · change iteratedIntegral (.refl (forget u)) _ = _ + _ * iteratedIntegral (.refl (forget u)) _
    simp
  intro v γ
  have d := (pathDeriv_of_hol (fun z : slit => (z : ℂ)) (fun _ => regAt_subtype_val) γ).chain
    (li2_deriv v.property.1 v.property.2)
  refine ⟨_, (iteratedIntegral_deriv_cons ..).map (hol_forget _),
    (((HasPathDerivAt.const γ (li2 u)).sub d).add
      (((single_deriv ..).map (hol_forget _)).const_mul (logB u))).congr ?_⟩
  rintro p t rfl hp
  rw [integral_true, poleForm_eval _ _ ((hol_forget _).comp hp), OneForm.d_eval _ _ hp]
  simp only [pole_zero, Function.comp_apply, forget_coe, Function.comp_def, sub_zero, logB]
  ring

theorem integral_AB (γ : πpath u v) :
    AB (γ.map forget) = li2 v - li2 u - logB u * A (γ.map forget) := by
  rw [AB, integral_false_true]
  ring

end
end Li2Project.Paths
