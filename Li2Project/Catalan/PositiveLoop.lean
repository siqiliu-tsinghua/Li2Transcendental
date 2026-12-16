module

public import Li2Project.Catalan.SymmetricPaths

/-!
Varying the radius gives a homotopy relative to both endpoints. After the
common radial leg is cancelled, the right arc followed by the reverse of
the left arc is a single positive turn. This verifies OAI's small-circle
definition of positive local monodromy for the actual loop γ₋⁻¹γ₊.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric
open OAI.NumberTheory.Transcendence Curves
open Paths Set
open scoped unitInterval
local notation "ι" => Complex.I

theorem stem_family (b : Bool) :
    Continuous (fun p : Radius × I => stem b p.1 p.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : Radius × I => radial b p.1 p.2)
  unfold radial scale
  fun_prop

theorem arc_family (b : Bool) :
    Continuous (fun p : Radius × I => arc b p.1 p.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : Radius × I => circle b p.1 p.2)
  unfold circle
  fun_prop

theorem route_family (b : Bool) :
    Continuous (fun p : Radius × I => route b p.1 p.2) :=
  Path.trans_continuous_family _
    (Path.trans_continuous_family (stem false) (stem_family false) (arc b) (arc_family b))
    _ (Path.symm_continuous_family (stem true) (stem_family true))

private theorem family_homotopy {D E : Type} [TopologicalSpace D] [TopologicalSpace E]
    {u v : E} (p : D → Path u v) (hc : Continuous (fun w : D × I => p w.1 w.2))
    {r s : D} (a : Path r s) : Path.Homotopic (p r) (p s) := by
  refine ⟨{
    toFun := (fun w : D × I => p w.1 w.2) ∘ (fun z : I × I => (a z.1, z.2))
    continuous_toFun := hc.comp (show Continuous (fun z : I × I => (a z.1, z.2)) by fun_prop)
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t; simp
  · intro t; simp
  · intro t u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl <;> simp

theorem route_homotopic (b : Bool) (r s : Radius) : Path.Homotopic (route b r) (route b s) := by
  let : PathConnectedSpace Radius :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo (0 : ℝ) 1).isPathConnected ⟨r.val, r.property⟩)
  exact family_homotopy (route b) (route_family b) (PathConnectedSpace.somePath r s)

theorem gamma_eq_project (b : Bool) (r : Radius) : gamma b = project (route b r) :=
  congrArg (fun p => Path.Homotopic.Quotient.map p forget)
    (Path.Homotopic.Quotient.eq.mpr (route_homotopic b half r))

def turn (r : Radius) : Path (edge false r) (edge false r) :=
  (arc true r).trans (arc false r).symm

theorem turn_apply (r : Radius) (s : I) :
    (turn r s : ℂ) = -ι * r.val * Complex.exp (2 * Real.pi * ι * (s : ℝ)) := by
  rw [turn, Path.trans_apply]
  split
  · change circle true r (2 * (s : ℝ)) = _
    unfold circle
    congr 2
    simp [angle]
    ring
  · rw [Path.symm_apply]
    change circle false r _ = _
    simp only [circle, angle, unitInterval.coe_symm_eq]
    push_cast
    rw [show -(Real.pi : ℂ) * (1 - (2 * (s : ℝ) - 1)) * ι =
      2 * (Real.pi : ℂ) * ι * (s : ℝ) - 2 * Real.pi * ι by ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

theorem loopZero_eq (r : Radius) :
    loopZero = ((project (stem false r)).trans (project (turn r))).trans
      (project (stem false r)).symm := by
  suffices h : (((project (stem false r)).trans (project (turn r))).trans
      (project (stem false r)).symm).trans (gamma false) = gamma true by
    rw [loopZero, ← h, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  rw [gamma_eq_project true r, gamma_eq_project false r]
  simp only [turn, route, project_trans, project_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (project (stem false r)).symm
    (project (stem false r)), Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  rw [← Path.Homotopic.Quotient.trans_assoc (project (arc false r)).symm
    (project (arc false r)), Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

theorem loopZero_positive : PositiveAround (poles false) loopZero := by
  intro ε hε
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hε (zero_lt_one : (0 : ℝ) < 1))
  let r : Radius := ⟨a, ha, (lt_min_iff.mp ha').2⟩
  refine ⟨-ι * a, forget (edge false r), project (stem false r),
    (turn r).map forget.continuous, ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ha.ne')
  · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_of_nonneg ha.le]
    exact (lt_min_iff.mp ha').1
  · intro t
    rw [pole_zero, zero_add]
    exact turn_apply r t
  · rw [Path.Homotopic.Quotient.mk_map]
    exact loopZero_eq r

end Li2Project.Symmetric
