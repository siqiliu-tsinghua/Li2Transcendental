module

public import Li2Project.Catalan.Arcs
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
The three faces of the path pair. The two scalar coordinates are in
increasing time order. In the cellular cobar complex the order is reversed.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Faces
open Paths

abbrev Plane := Fin 2 → ℂ

def equation (i : Fin 3) (z : Plane) : ℂ :=
  ![z 0 - (x : ℂ), z 1 - z 0, (y : ℂ) - z 1] i

def face (i : Fin 3) : Set Plane := {z | (∀ j, z j ∈ X) ∧ equation i z = 0}

theorem no_triple (z : Plane) : ¬∀ i, equation i z = 0 := by
  intro h
  have h0 : z 0 = (x : ℂ) := sub_eq_zero.mp (h 0)
  have h1 : z 1 = z 0 := sub_eq_zero.mp (h 1)
  have h2 : (y : ℂ) = z 1 := sub_eq_zero.mp (h 2)
  exact endpoints_ne (Subtype.ext (h2.trans (h1.trans h0)).symm)

theorem triple_empty : (⋂ i, face i) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  exact fun z hz => no_triple z fun i => (Set.mem_iInter.mp hz i).2

def normal (i : Fin 3) : Plane →L[ℂ] ℂ :=
  let a : Plane →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  let b : Plane →L[ℂ] ℂ := ContinuousLinearMap.proj 1
  ![a,b-a,-b] i

theorem derivative (i : Fin 3) (z : Plane) :
    HasFDerivAt (equation i) (normal i) z := by
  have h (j : Fin 2) := hasFDerivAt_apply (𝕜 := ℂ) j z
  fin_cases i
  · exact (h 0).sub_const _
  · exact (h 1).sub (h 0)
  · exact (h 1).const_sub _

/-- Each ordered pair of different defining equations is a local coordinate
system. In fact its differential has an explicit inverse at every point. -/
theorem transverse (i j : Fin 3) (hij : i ≠ j) (z : Plane) :
    Function.Bijective fun v : Plane =>
      (fderiv ℂ (equation i) z v, fderiv ℂ (equation j) z v) := by
  rw [(derivative i z).fderiv,(derivative j z).fderiv]
  let inv (u : ℂ × ℂ) : Plane :=
    let third := -(u.1+u.2)
    let solve (k : Fin 3) := if i = k then u.1 else if j = k then u.2 else third
    ![solve 0,-solve 2]
  constructor
  · have hl : Function.LeftInverse inv (fun v : Plane => (normal i v,normal j v)) := by
      intro v
      funext k
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals fin_cases k <;> simp [inv,normal]
    exact hl.injective
  · have hr : Function.RightInverse inv (fun v : Plane => (normal i v,normal j v)) := by
      intro u
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals apply Prod.ext <;> simp [inv,normal]
    exact hr.surjective

end Li2Project.Symmetric.Faces
