module

public import Li2Project.Conditional.DegreeTwo
public import Li2Project.Conditional.LogFamily
public import Li2Project.Bridge.OneField
import OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods
import Li2Project.Bridge.Geometric

/-! Weight projections at the two degrees used for logarithms and dilogarithms. -/

public section

namespace Li2Project
open OAI.NumberTheory.Transcendence Curves MixedTate MumfordTate

attribute [local instance] Bridge.freeLine Bridge.oneKummer Bridge.geometricGeneric

theorem independent_logList {ι : Type*} {z : ι → ℂ}
    (ha : ∀ i, z i ∈ qbar) (hl : LinearIndependent ℚ (logList z)) :
    AlgebraicIndependent qbar (logList z) :=
  algebraicIndependent_logarithms _ _ (logList_algebraic_exp ha hl) hl

theorem independent_tate : AlgebraicIndependent qbar (fun _ : Unit => tatePeriod) :=
  algebraicIndependent_logarithms _ _ (fun _ => by rw [exp_tatePeriod]; exact qbar.one_mem)
    (linearIndependent_unique_iff.mpr tatePeriod_ne_zero)

theorem weighted_log_projection (D : CDer) (hπ : D piC = 0) :
    ∃ E : CDer, LogVelocity E ∧ WeightVelocity HGeometric (-2) D E ∧
      ∀ x : ℂ, Complex.exp x ∈ qbar → E x = D x :=
  weighted_log_projection_of_geometric Bridge.mtPaths Bridge.mtGeo Bridge.oneGeometric D hπ

theorem log_projection : LogProjection := by
  intro D hπ
  obtain ⟨E, hv, _, he⟩ := weighted_log_projection D hπ
  exact ⟨E, hv, he⟩

theorem degree_two_projection : DegreeTwoProjection :=
  degree_two_of_geometric Bridge.mtPaths Bridge.mtGeo Bridge.oneGeometric
    Bridge.shortF1 piC_mem_F1

end Li2Project
