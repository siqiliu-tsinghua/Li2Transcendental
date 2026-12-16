module

public import Li2Project.Orbit.Descent
public import Li2Project.Orbit.Matrix
public import OAI.NumberTheory.Transcendence.Groups.Group.Basic
public import OAI.NumberTheory.Transcendence.Groups.Affine.Units

/-!
Pass right stability from arithmetic images over the various coefficient
fields to the whole complex identity component of the algebraic group.
A finite-index restriction leaves this component unchanged.
-/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence Groups Matrix MvPolynomial

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G]

def arithmeticComponent (ρ : G →* GL ι ℂ) : Subgroup (GL ι ℂ) :=
  zIdentityComponent (zSubgroupClosure (ρ.range : Set (GL ι ℂ)))

theorem component_subset (ρ : G →* GL ι ℂ) {H : Subgroup G} (h : H.index ≠ 0) :
    (arithmeticComponent ρ : Set (GL ι ℂ)) ⊆ zClosure (H.map ρ : Set (GL ι ℂ)) := by
  have hf : (H.map ρ).relIndex ρ.range ≠ 0 := by
    rw [MonoidHom.range_eq_map, ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right]
    exact ne_zero_of_dvd_ne_zero h (Subgroup.index_dvd_of_le (Subgroup.le_comap_map _ _))
  rw [← coe_zSubgroupClosure]
  exact (zIdentityComponent_zSubgroupClosure_mono hf).trans (zIdentityComponent_le _)

theorem regular_right_eval {K : Type} [Field K] [Algebra K ℂ]
    (P : Matrix ι ι ℂ) (f : MvPolynomial (ι × ι) K) :
    Regular fun g : GL ι ℂ => aeval (entries (P * g.val)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact regular_const
  | add f h hf hh =>
    simp only [map_add]
    exact hf.add hh
  | mul_X f i hf =>
    simp only [map_mul, aeval_X]
    exact hf.mul ((regular_const.matrix_mul regular_units_val).matrix_apply i.1 i.2)

theorem preserves_component (ρ : G →* GL ι ℂ) (P : Matrix ι ι ℂ)
    (h : ∀ K : IntermediateField ℚ ℂ, [NumberField K] → Complex.I ∈ K →
      ∃ H : Subgroup G, H.index ≠ 0 ∧
        ∀ σ ∈ H, PreservesOver K (entries P) (entries (P * (ρ σ).val)))
    {u : GL ι ℂ} (hu : u ∈ arithmeticComponent ρ) :
    Preserves (entries P) (entries (P * u.val)) := by
  intro f hf
  obtain ⟨K,_,hi,q,hq⟩ := descent f
  obtain ⟨H,hH,he⟩ := h K hi
  rw [← hq]
  apply (regular_right_eval P q).eqOn_zClosure (regular_const (y := 0)) _
    (component_subset ρ hH hu)
  rintro _ ⟨σ,hσ,rfl⟩
  exact he σ hσ q ((hq _).trans hf)

theorem regular_line_mem_component (ρ : G →* GL ι ℂ)
    (γ : ℂ → GL ι ℂ) (hγ : Regular γ) (h0 : γ 0 = 1)
    (h : ∀ n : ℕ, γ n ∈ ρ.range) (t : ℂ) : γ t ∈ arithmeticComponent ρ := by
  have hline : γ '' Set.univ ⊆ zSubgroupClosure (ρ.range : Set (GL ι ℂ)) := by
    rw [coe_zSubgroupClosure]
    rintro _ ⟨u,_,rfl⟩
    have hm : Set.MapsTo γ (Set.range (Nat.cast : ℕ → ℂ)) (ρ.range : Set (GL ι ℂ)) := by
      rintro _ ⟨n,rfl⟩
      exact h n
    apply hγ.mapsTo_zClosure hm
    rw [zClosure_eq_univ_of_infinite (Set.infinite_range_of_injective Nat.cast_injective)]
    trivial
  exact (zIrreducible_univ_complex.zConnected.image hγ).subset_zIdentityComponent hline
    ⟨0, Set.mem_univ _, h0⟩ ⟨t, Set.mem_univ _, rfl⟩

end Li2Project
