module

import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Li
import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Velocity

open OAI.NumberTheory.Transcendence
open Curves MixedTate Groups
noncomputable section

#check @hasSum_pathLi
#check @pathMatrix_spec
#check @pathMatrix_mem_bet
#check @IsTraverse.exp_single
#check @liProjection_dhom
#check @RSys.Pred.IsHGeneric.velocity_weight
#check @WeightVelocity.exists_of_generic
#check @TMatrix.velocity_part
#print axioms OAI.NumberTheory.Transcendence.Curves.hasSum_pathLi
#print axioms OAI.NumberTheory.Transcendence.MixedTate.TMatrix.velocity_part

private def third : ℂˣ := Units.mk0 (1 / 3 : ℂ) (by norm_num)
private def fifth : ℂˣ := Units.mk0 (1 / 5 : ℂ) (by norm_num)
private def ii : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

example : HasSum (fun n : ℕ => (1 / 3 : ℂ)^n / (n : ℂ)^2) (pathLi 1 third) :=
  hasSum_pathLi (ξ := third) (by norm_num [third, norm_div]) 1 one_pos

example : HasSum (fun n : ℕ => Complex.I^n / (n : ℂ)^2) (pathLi 1 ii) :=
  hasSum_pathLi (ξ := ii) (by simp [ii]) 1 one_pos

example : (liMatrix third 2).deg ⟨[false,true], by decide⟩ = 2 := rfl
example : (liMatrix ii 2).deg ⟨[true], by decide⟩ = 1 := rfl

/-- Quantifiers place the choice of E outside all three specializations. -/
example {C : RSys.Pred qbar HT} (hc : C.IsGeneric) (D : CDer)
    (h3 : C (liMatrix third 2).toSys) (h5 : C (liMatrix fifth 2).toSys)
    (hi : C (liMatrix ii 2).toSys) :
    ∃ E, (liMatrix third 2).toSys.VelocityPart id (-2) D E ∧
      (liMatrix fifth 2).toSys.VelocityPart id (-2) D E ∧
      (liMatrix ii 2).toSys.VelocityPart id (-2) D E := by
  obtain ⟨E, hE⟩ := WeightVelocity.exists_of_generic hc (-2) D
  exact ⟨E, hE h3, hE h5, hE hi⟩
