module

public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsBasis
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.NoncommRing

/-!
Seven integral coordinates in the *same* truncated word algebra as OAI's
Betti and profinite path maps. Products concatenate in the written order.
-/

@[expose] public noncomputable section

namespace Li2Project.Magnus
open OAI.NumberTheory.Transcendence.Curves
open Series

abbrev M (R : Type) := TWords R Bool 2

variable {R : Type} [CommRing R]

theorem ext {u v : M R} (hc : u [] = v []) (hl : ∀ i, u [i] = v [i])
    (hq : ∀ i j, u [i,j] = v [i,j]) : u = v := by
  refine Series.ext fun l h => ?_
  rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, w⟩⟩⟩
  · exact hc
  · exact hl i
  · exact hq i j
  · simp at h

theorem mul_single (u v : M R) (i : Bool) :
    (u * v) [i] = u [] * v [i] + u [i] * v [] := by
  rw [mul_apply _ _ (by simp)]
  simp [sum_splits_cons]

theorem mul_pair (u v : M R) (i j : Bool) :
    (u * v) [i,j] = u [] * v [i,j] + (u [i] * v [j] + u [i,j] * v []) := by
  rw [mul_apply _ _ (by simp)]
  simp [sum_splits_cons]

theorem X_mul_X (i j : Bool) : X i * X j = (W [i,j] : M R) := W_mul_W [i] [j]

def quadratic (q : Bool → Bool → R) : M R :=
  ∑ i : Bool, ∑ j : Bool, q i j • (X i * X j : M R)

@[simp] theorem quadratic_nil (q : Bool → Bool → R) : quadratic q [] = 0 := by
  simp [quadratic, X_mul_X]

@[simp] theorem quadratic_single (q : Bool → Bool → R) (i) :
    quadratic q [i] = 0 := by simp [quadratic, X_mul_X]

@[simp] theorem quadratic_pair (q : Bool → Bool → R) (i j) :
    quadratic q [i,j] = q i j := by
  cases i <;> cases j <;> simp [quadratic, X_mul_X]

def assemble (a : R) (l : Bool → R) (q : Bool → Bool → R) : M R :=
  a • (1 : M R) + (∑ i : Bool, l i • (X i : M R)) + quadratic q

/-- One constant term, two letters, four ordered pairs. -/
def seven : M R ≃ R × (Bool → R) × (Bool → Bool → R) where
  toFun u := (u [], fun i => u [i], fun i j => u [i,j])
  invFun p := assemble p.1 p.2.1 p.2.2
  left_inv u := by
    apply ext
    · simp [assemble]
    · intro i
      cases i <;> simp [assemble]
    · intro i j
      simp [assemble]
  right_inv p := by
    rcases p with ⟨a, l, q⟩
    refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
    · simp [assemble]
    · cases i <;> simp [assemble]
    · simp [assemble]

theorem associative (u v w : M R) : u * v * w = u * (v * w) := mul_assoc ..

def filtration (R : Type) [CommRing R] (n : ℕ) : Ideal (M R) where
  carrier := {u | u.OrderGE n}
  zero_mem' := OrderGE.zero n
  add_mem' := fun ha hb => OrderGE.add ha hb
  smul_mem' := fun a _ hb => OrderGE.mul_left hb a

abbrev J (R : Type) [CommRing R] := filtration R 1

theorem mem_J {u : M R} : u ∈ J R ↔ u [] = 0 := orderGE_one_nil

theorem filtration_mul (m n : ℕ) :
    filtration R m * filtration R n ≤ filtration R (m+n) :=
  Ideal.mul_le.mpr (fun _ hu _ hv => OrderGE.mul hu hv)

theorem J_sq : J R ^ 2 = filtration R 2 := by
  rw [Submodule.pow_succ, Submodule.pow_one]
  apply le_antisymm (filtration_mul 1 1)
  intro u hu
  have h : u.OrderGE 2 := hu
  have he : u = quadratic (fun i j => u [i,j]) := by
    apply ext
    · simp [h [] (by simp)]
    · intro i; simp [h [i] (by simp)]
    · intro i j; simp
  rw [he, quadratic]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [← smul_mul_assoc]
  exact Ideal.mul_mem_mul (mem_J.mpr (by simp)) (mem_J.mpr (by simp))

theorem J_cube : J R ^ 3 = ⊥ := by
  rw [show 3 = 2 + 1 by rfl, Submodule.pow_succ, J_sq]
  apply le_bot_iff.mp
  intro u hu
  have h : u.OrderGE (2+1) := filtration_mul 2 1 hu
  exact (orderGE_succ_iff u).mp h

theorem triple_zero {u v w : M R} (hu : u ∈ J R) (hv : v ∈ J R) (hw : w ∈ J R) :
    u * v * w = 0 :=
  (orderGE_succ_iff _).mp ((OrderGE.mul hu hv).mul hw)

theorem inverse_formula {u : M R} (hu : u ∈ J R) :
    (1 + u) * (1 - u + u^2) = 1 ∧ (1 - u + u^2) * (1 + u) = 1 := by
  have h : u ^ 3 = 0 := Series.pow_eq_zero (mem_J.mp hu)
  constructor
  · calc
      _ = 1 + u ^ 3 := by noncomm_ring
      _ = 1 := by rw [h, add_zero]
  · calc
      _ = 1 + u ^ 3 := by noncomm_ring
      _ = 1 := by rw [h, add_zero]

end Li2Project.Magnus
