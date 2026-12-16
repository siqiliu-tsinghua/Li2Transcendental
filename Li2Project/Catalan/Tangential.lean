module

public import Li2Project.Catalan.Columns
public import Li2Project.Catalan.KummerParity
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Traverse

/-!
The rational tangent at zero. Normalize the logarithm of the second
unit by a turn at 1. Two shuffle series with the same two letters and
the same mixed coefficient agree through degree two. This identifies
the transported tangential inertia with the actual loop γ₋⁻¹γ₊.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric
open OAI.NumberTheory.Transcendence Curves Curves.Tangent
open Paths Magnus

abbrev sourcePoint : Endpoint ℂ := (x, 1)
abbrev originPoint : Endpoint ℂ := (0, 1)
abbrev onePoint : Endpoint ℂ := (1, 1)

abbrev cut₂ : Words ℂ Bool →ₐ[ℂ] M ℂ := Series.trunc (Bound.le_top _)

theorem shuffle_pair {U : Words ℂ Bool} (h : IsShuffle U) (i j : Bool) :
    cut₂ U [i,j] + cut₂ U [j,i] = cut₂ U [i] * cut₂ U [j] := by
  simpa [cut₂, shuffleSum_cons_cons] using h.shuffle [i] [j]

theorem equal_cut₂ {U V : Words ℂ Bool} (hu : IsShuffle U) (hv : IsShuffle V)
    (h : ∀ i, cut₂ U [i] = cut₂ V [i]) (e : cut₂ U [false,true] = cut₂ V [false,true]) :
    cut₂ U = cut₂ V := by
  have s (i j : Bool) := shuffle_pair hu i j
  have t (i j : Bool) := shuffle_pair hv i j
  apply Magnus.ext
  · simp [cut₂, hu.nil, hv.nil]
  · exact h
  · intro i j
    have a := s i j
    rw [h i,h j,← t] at a
    cases i <;> cases j
    · linear_combination a / 2
    · exact e
    · exact add_right_cancel (by rw [e] at a; exact a)
    · linear_combination a / 2

theorem exp_origin_A {V : Words ℂ Bool} (h : IsTraverse poles sourcePoint originPoint V) :
    Complex.exp (V [false]) = Complex.I := by
  rw [h.exp_single, pole_zero, Endpoint.gap_eq originPoint,
    Endpoint.gap_ne _ (show sourcePoint.1 ≠ 0 from neg_ne_zero.mpr Complex.I_ne_zero)]
  change (1 : ℂ) / (-Complex.I - 0) = _
  rw [sub_zero, one_div, inv_neg, Complex.inv_I, neg_neg]

theorem exp_origin_B {V : Words ℂ Bool} (h : IsTraverse poles sourcePoint originPoint V) :
    Complex.exp (V [true]) = (1 + Complex.I)⁻¹ := by
  have hx : sourcePoint.1 ≠ 1 := ne_pole poles x true
  rw [h.exp_single, pole_one, Endpoint.gap_ne _ (show originPoint.1 ≠ 1 from zero_ne_one),
    Endpoint.gap_ne _ hx]
  change ((0 : ℂ) - 1) / (-Complex.I - 1) = _
  rw [← neg_div_neg_eq, neg_sub, neg_sub, sub_zero, sub_neg_eq_add, one_div]

theorem turn_at_one (n : ℤ) :
    ∃ U, IsTraverse poles sourcePoint sourcePoint U ∧ U [true] = n * tatePeriod := by
  obtain ⟨V,h⟩ := IsTraverse.exists_traverse poles sourcePoint onePoint
  have he := IsTraverse.change_direction poles onePoint onePoint rfl (n * tatePeriod)
    (by rw [tatePeriod, Complex.exp_int_mul_two_pi_mul_I, one_mul])
  rw [residue_eq_X poles onePoint.1 true rfl] at he
  refine ⟨_, h.antipode.mul (he.mul h), ?_⟩
  simp [Series.mul_singleton, h.aug, Series.X_apply, Series.antipode_apply]

private theorem exists_normalized : ∃ V,
    IsTraverse poles sourcePoint originPoint V ∧ V [true] = logB (-Complex.I) := by
  obtain ⟨V,h⟩ := IsTraverse.exists_traverse poles sourcePoint originPoint
  have he : Complex.exp (logB (-Complex.I)) = Complex.exp (V [true]) := by
    rw [exp_origin_B h, logB, sub_neg_eq_add, Complex.exp_neg, Complex.exp_log one_add_I_ne]
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  obtain ⟨U,hu,hu'⟩ := turn_at_one n
  refine ⟨_, h.mul hu, ?_⟩
  rw [Series.mul_singleton, hu.aug, h.aug, one_mul, mul_one, hu', add_comm]
  exact hn.symm

def localInertia : Words ℂ Bool := Series.exp (tatePeriod • Series.X false)

theorem local_traverse : IsTraverse poles originPoint originPoint localInertia :=
  IsTraverse.inertia poles originPoint false rfl

theorem local_mixed : cut₂ localInertia [false,true] = 0 := by
  simp [cut₂, localInertia, Series.exp, Series.univariate_smul_X_apply, List.replicate_succ]

/-- A traverse from −i to (0,1) transporting positive local inertia
to the loop obtained from the two semicircles, modulo J³. -/
def ToZero (V : Words ℂ Bool) : Prop :=
  IsTraverse poles sourcePoint originPoint V ∧
    hol loopZero = cut₂ (Series.antipode V * localInertia * V)

private theorem normalized_intertwines {V : Words ℂ Bool}
    (h : IsTraverse poles sourcePoint originPoint V ∧ V [true] = logB (-Complex.I)) :
    cut₂ V * hol loopZero = cut₂ localInertia * cut₂ V := by
  let W := poleHolonomy poles .top loopZero
  have hw : IsTraverse poles sourcePoint sourcePoint W :=
    (IsTraverse.ordinary_iff x.property x.property).mpr ⟨loopZero,rfl⟩
  have e : cut₂ W = hol loopZero := trunc_holonomy ..
  have hn : cut₂ V [] = 1 := by simpa [cut₂, Series.aug_apply] using h.1.aug
  have ht : cut₂ V [true] = logB (-Complex.I) := by simpa [cut₂] using h.2
  have he : cut₂ localInertia [] = 1 := by simpa [cut₂, Series.aug_apply] using local_traverse.aug
  have hs (i : Bool) : cut₂ localInertia [i] = hol loopZero [i] := by
    cases i <;> simp [cut₂, localInertia, Series.X_apply]
  rw [← e, ← map_mul, ← map_mul]
  apply equal_cut₂ (h.1.mul hw).shuffle (local_traverse.mul h.1).shuffle
  · intro i
    rw [map_mul, map_mul, e, mul_single, mul_single, hs, he, hn, hol_nil]
    ring
  · rw [map_mul, map_mul, e, mul_pair, mul_pair, hs, he, hn, local_mixed, ht, hol_nil,
      hol_AB, AB_loopZero, hol_B, B_loopZero, hol_A, A_loopZero]
    ring

theorem ToZero.inertia {V : Words ℂ Bool} (h : ToZero V) :
    hol loopZero = cut₂ (Series.antipode V * localInertia * V) := h.2

theorem ToZero.intertwines {V : Words ℂ Bool} (h : ToZero V) :
    cut₂ V * hol loopZero = cut₂ localInertia * cut₂ V := by
  rw [h.inertia, ← map_mul, ← mul_assoc, ← mul_assoc,
    ← h.1.shuffle.inverse_eq_antipode, Ring.mul_inverse_cancel _ h.1.unit, one_mul, map_mul]

/-- The mixed coefficient of the inertia equation fixes the logarithmic sheet. -/
theorem ToZero.normalized {V : Words ℂ Bool} (h : ToZero V) :
    V [true] = logB (-Complex.I) := by
  have e := congrArg (fun u : M ℂ => u [false,true]) h.intertwines
  have hn : cut₂ V [] = 1 := by simpa [cut₂, Series.aug_apply] using h.1.aug
  have he : cut₂ localInertia [] = 1 := by simpa [cut₂, Series.aug_apply] using local_traverse.aug
  have hs : cut₂ localInertia [false] = tatePeriod := by
    simp [cut₂, localInertia, Series.X_apply]
  simp only [mul_pair, hn, he, hs, local_mixed, hol_nil, hol_AB, AB_loopZero, hol_B,
    B_loopZero] at e
  have ht : cut₂ V [true] = V [true] := by simp [cut₂]
  rw [ht] at e
  apply mul_left_cancel₀ tatePeriod_ne_zero
  linear_combination -e

theorem toZero_iff {V : Words ℂ Bool} : ToZero V ↔
    IsTraverse poles sourcePoint originPoint V ∧ V [true] = logB (-Complex.I) := by
  refine ⟨fun h => ⟨h.1,h.normalized⟩, fun h => ⟨h.1,?_⟩⟩
  rw [map_mul, map_mul, mul_assoc, ← normalized_intertwines h, ← mul_assoc, ← map_mul,
    ← h.1.shuffle.inverse_eq_antipode, Ring.inverse_mul_cancel _ h.1.unit, map_one, one_mul]

theorem exists_toZero : ∃ V, ToZero V :=
  exists_normalized.imp fun _ => toZero_iff.mpr

end Li2Project.Symmetric
