module

public import Li2Project.Orbit.Component
public import OAI.NumberTheory.Transcendence.Groups.Group.Rational
public import OAI.NumberTheory.Transcendence.Groups.Affine.Descent

/-!
Descent of a right action to the rational algebraic subgroup generated
by its conjugates. At an algebraic matrix one can substitute the matrix
entries in the original relations. Density of algebraic points lets us
perform this composition before closing up to an algebraic group.
-/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence Groups Matrix MvPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P Q : Matrix ι ι ℂ} {u v : GL ι ℂ}

theorem PreservesOver.right_mul {K : Type} [Field K] [Algebra K ℂ]
    (h : PreservesOver K (entries P) (entries Q)) (hu : IsRationalPoint K u) :
    PreservesOver K (entries (P * u.val)) (entries (Q * u.val)) := by
  obtain ⟨A,hA⟩ := isRationalPoint_matrix_iff_range.mp (isRationalPoint_gl_iff.mp hu)
  let f (i : ι × ι) : MvPolynomial (ι × ι) K := ∑ j, X (i.1,j) * C (A j i.2)
  have he (M : Matrix ι ι ℂ) (i : ι × ι) :
      aeval (entries M) (f i) = entries (M * u.val) i := by
    simp [f, entries, Matrix.mul_apply, ← hA]
  exact h.coordinates f (he P) (he Q)

theorem preserves_mul (hu : Preserves (entries P) (entries (P * u.val)))
    (hv : Preserves (entries P) (entries (P * v.val))) (hr : IsRationalPoint qbar v) :
    Preserves (entries P) (entries (P * (u*v).val)) := by
  rw [Units.val_mul, ← mul_assoc]
  exact hv.trans (hu.right_mul hr)

/-- The subgroup on which substitution is already legitimate. -/
def algebraicStabilizer (P : Matrix ι ι ℂ) : Subgroup (GL ι ℂ) where
  carrier := {u | IsRationalPoint qbar u ∧
    Preserves (entries P) (entries (P * u.val)) ∧
    Preserves (entries P) (entries (P * (u⁻¹).val))}
  one_mem' := by simp [PreservesOver.refl]
  mul_mem' := by
    rintro u v ⟨hu,h,h'⟩ ⟨hv,k,k'⟩
    refine ⟨hu.mul hv,preserves_mul h k hv,?_⟩
    rw [_root_.mul_inv_rev]
    exact preserves_mul k' h' hu.inv
  inv_mem' := by
    rintro u ⟨hu,h,h'⟩
    exact ⟨hu.inv,h',by rwa [inv_inv]⟩

theorem preserves_right_closure {S : Set (GL ι ℂ)}
    (h : ∀ u ∈ S, Preserves (entries P) (entries (P * u.val))) (hu : u ∈ zClosure S) :
    Preserves (entries P) (entries (P * u.val)) := by
  intro f hf
  exact (regular_right_eval P f).eqOn_zClosure (regular_const (y := 0))
    (fun _ hv => h _ hv f hf) hu

theorem preserves_rational_group (P : Matrix ι ι ℂ) (H : Subgroup (GL ι ℂ))
    (h : ∀ σ : GalC, ∀ g ∈ H, Preserves (entries P) (entries (P * (twist σ g).val)))
    (hu : u ∈ zSubgroupClosureOver ℚ (H : Set (GL ι ℂ))) :
    Preserves (entries P) (entries (P * u.val)) := by
  let S := zClosureOver ℚ (H : Set (GL ι ℂ))
  have he : ∀ v ∈ S, Preserves (entries P) (entries (P * v.val)) := by
    intro v hv
    apply preserves_right_closure _ hv
    simp only [Set.mem_iUnion]
    rintro _ ⟨σ,_,g,hg,rfl⟩
    exact h σ g hg
  have hi : ∀ v ∈ S, v⁻¹ ∈ S := by
    intro v hv
    apply regular_inv.mapsTo_zClosure _ hv
    intro w hw
    simp only [Set.mem_iUnion] at hw ⊢
    obtain ⟨σ,hσ,g,hg,rfl⟩ := hw
    exact ⟨σ,hσ,_,H.inv_mem hg,twist_inv σ g⟩
  have hd : DefinedOver qbar S := definedOver_zClosureOver.of_rat qbar
  have hc : ZClosed S := zClosed_zClosureOver
  have hs : S ⊆ zClosure (algebraicStabilizer P : Set (GL ι ℂ)) := by
    rw [← hc.zClosure_isRationalPoint hd]
    apply zClosure_mono
    exact fun v hv => ⟨hv.2,he v hv.1,he _ (hi v hv.1)⟩
  have hle : zSubgroupClosureOver ℚ (H : Set (GL ι ℂ)) ≤
      zSubgroupClosure (algebraicStabilizer P : Set (GL ι ℂ)) := by
    rw [zSubgroupClosureOver_eq]
    exact zSubgroupClosure_minimal (hs.trans (zClosure_subset_zSubgroupClosure _))
      (zClosed_zSubgroupClosure _)
  have hx := hle hu
  rw [← SetLike.mem_coe, coe_zSubgroupClosure] at hx
  exact preserves_right_closure (fun _ hv => hv.2.1) hx

end Li2Project
