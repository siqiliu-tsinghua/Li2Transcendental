module

public import Li2Project.Catalan.Unipotent
public import Li2Project.Orbit.Component

/-!
The simultaneous representation on the path lattice and the Tate line
for every automorphism fixing i. After a purely algebraic embedding, our
polynomial exponential belongs to the identity component of its image closure.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Arithmetic
open OAI.NumberTheory.Transcendence Curves Schanuel.Kummer Matrix Groups
open Etale Magnus

def fixI : Subgroup Gal(ℂ/ℚ) where
  carrier := {σ | σ Complex.I = Complex.I}
  one_mem' := rfl
  mul_mem' := by
    intro σ τ hs ht
    change σ (τ Complex.I) = Complex.I
    rw [show τ Complex.I = _ from ht]
    exact hs
  inv_mem' := by
    intro σ hs
    change σ.symm Complex.I = Complex.I
    exact σ.injective (by rw [AlgEquiv.apply_symm_apply]; exact Eq.symm hs)

theorem fixes_x (σ : fixI) : σ.val (x : ℂ) = x := by
  rw [x_coe, map_neg, show σ.val Complex.I = Complex.I from σ.property]

theorem fixes_y (σ : fixI) : σ.val (y : ℂ) = y := σ.property

variable [FreeLine] [ProGalois]

theorem push_id : push (1 : Gal(ℂ/ℚ)) x y = LinearMap.id :=
  positiveBasis.proBetti_ext x y (fun p => push_eval (p := p) (q := p) (ProPath.GalRel.one _))

theorem push_comp (σ τ : fixI) :
    push (σ*τ).val x y = (push σ.val x y).comp (push τ.val x y) := by
  apply positiveBasis.proBetti_ext x y
  intro p
  obtain ⟨q,h⟩ := exists_rel (fixes_x τ) (fixes_y τ) p
  obtain ⟨r,k⟩ := exists_rel (fixes_x σ) (fixes_y σ) q
  have hh : Etale.Rel (σ*τ).val p r := ProPath.GalRel.mul h k
  change push (σ*τ).val x y (words p) = push σ.val x y (push τ.val x y (words p))
  rw [push_eval h, push_eval k, push_eval hh]

theorem action_one : action 1 = LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply (bettiChart ℤ_[2]).injective
  rw [action_spec, push_id, LinearMap.id_apply, LinearMap.id_apply]

theorem action_mul (σ τ : fixI) :
    action (σ*τ).val = (action σ.val).comp (action τ.val) := by
  apply LinearMap.ext
  intro v
  apply (bettiChart ℤ_[2]).injective
  rw [action_spec, push_comp, LinearMap.comp_apply, LinearMap.comp_apply, action_spec, action_spec]

def integralAction : fixI →* Matrix Total Total ℤ_[2] where
  toFun σ := fromBlocks (Series.toMatrix (action σ.val)) 0 0
    ((χ σ.val).val • (1 : Matrix Unit Unit ℤ_[2]))
  map_one' := by simp [action_one, fromBlocks_one]
  map_mul' σ τ := by
    rw [action_mul, Series.toMatrix_comp, fromBlocks_multiply]
    simp [smul_smul, mul_comm]

def representation (e : ℤ_[2] →+* ℂ) : fixI →* GL Total ℂ :=
  (GeneralLinearGroup.map e).comp integralAction.toHomUnits

theorem representation_val (e : ℤ_[2] →+* ℂ) (σ : fixI) :
    (representation e σ).val =
      fromBlocks ((Series.toMatrix (action σ.val)).map e) 0 0
        (e (χ σ.val).val • (1 : Matrix Unit Unit ℂ)) := by
  change (integralAction σ).map e = _
  ext (i|⟨⟩) (j|⟨⟩) <;> simp [integralAction]

theorem representation_choice {σ : Gal(ℂ/ℚ)} (hs : KummerChoice σ) :
    representation emb ⟨σ,hs.fixes_I⟩ = GLline σ 1 := by
  apply Units.ext
  rw [representation_val, GLline_val, totalG_integral]
  rw [map_integralShear]
  simp only [action_eq hs, hs.cyclotomic, Units.val_one, map_one, one_smul, integralShear]
  congr 1
  ext i j
  rw [Matrix.map_apply, Series.toMatrix_apply, Series.toMatrix_apply, ← Series.map_apply,
    map_shear, Series.map_W]

theorem regular_GLline (σ : Gal(ℂ/ℚ)) : Regular (GLline σ) := by
  apply regular_units_iff.mpr
  constructor
  · change Regular (totalG σ)
    rw [show totalG σ = fun t => 1 + t • logG σ from funext (totalG_line σ)]
    exact regular_const.add (regular_id.smul regular_const)
  · change Regular (fun t => totalG σ (-t))
    simp only [totalG_line]
    exact regular_const.add (regular_id.neg.smul regular_const)

theorem GLline_mem {σ : Gal(ℂ/ℚ)} (hs : KummerChoice σ) (t : ℂ) :
    GLline σ t ∈ arithmeticComponent (representation emb) := by
  apply regular_line_mem_component _ _ (regular_GLline σ) (GLline_zero σ) _ t
  intro n
  refine ⟨(⟨σ,hs.fixes_I⟩ : fixI) ^ n, ?_⟩
  rw [map_pow, representation_choice hs, GLline_pow]

end Li2Project.Symmetric.Arithmetic
