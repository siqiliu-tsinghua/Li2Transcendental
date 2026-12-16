module

public import Li2Project.Conditional.Boundary
public import Li2Project.Conditional.Prime
public import OAI.NumberTheory.Transcendence.MixedTate.MT.API
public import OAI.NumberTheory.Transcendence.MixedTate.OneGeometric
public import OAI.NumberTheory.Transcendence.MixedTate.OneKummer
public import OAI.NumberTheory.Transcendence.Shared.PrimeLogs

/-!
One generic class supplies a single weight derivation for all systems, and a
single weight projection for each prime. The parameters in this file are the
precise upstream assembly nodes, not hypotheses about numerical Li₂ values.
-/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence
open Groups Curves MixedTate MumfordTate
open Period

theorem block_geometric_of_mt (hp : MTPaths) (hg : MTGeo)
    {ξ : ℂˣ} (hξ : (ξ : ℂ) ∈ qbar) : HGeometric (block ξ).toSys := by
  have poles (i) : liPole ξ i ∈ qbar := by
    cases i
    · exact qbar.zero_mem
    · exact qbar.inv_mem hξ
  exact hg _ _ _ _ (hp (x := origin) (y := finish) poles ⟨qbar.zero_mem, qbar.one_mem⟩
    ⟨qbar.one_mem, qbar.neg_mem qbar.one_mem⟩ 2)

/-- All algebraic off-cut inputs are evaluated by the same projection. -/
def PrimeVelocity (p : Nat.Primes) (E : CDer) : Prop :=
  PrimeDirection p E ∧ ∀ z : ℂ, z ∈ qbar → z ≠ 0 → OffCut z →
    E (li2 z) = E (Complex.log z) * logB z

theorem PrimeVelocity.toAction {p : Nat.Primes} {E : CDer}
    (h : PrimeVelocity p E) : PrimeAction p E := by
  refine primeAction_of_offCut h.1 ?_
  intro q h0 hc
  rw [h.2 (q : ℂ) (qbar.algebraMap_mem q) (by exact_mod_cast h0) hc,h.1.log_rat h0]

variable [FreeLine] [OneKummerTheory] [GeometricGeneric]

theorem weight_of_geometric (hp : MTPaths) (hg : MTGeo) (ho : OneGeometric) :
    ∃ D : CDer, D piC = -2 * piC ∧
      (∀ z : ℂ, Complex.exp z ∈ qbar → D z = -2 * z) ∧
      (∀ z : ℂ, z ∈ qbar → z ≠ 0 → OffCut z → D (li2 z) = -4 * li2 z) := by
  obtain ⟨D, hD⟩ := geometric_generic.velocity_weight
  have hlog : ∀ z : ℂ, Complex.exp z ∈ qbar → D z = -2 * z :=
    fun _ hz => weight_kummer (hD (ho _ _ _ _ (isOneMotivic_kummer hz)))
  refine ⟨D, ?_, hlog, ?_⟩
  · have ht := hlog tatePeriod (by simp)
    change D (2 * piC * Complex.I) = -2 * (2 * piC * Complex.I) at ht
    simp only [D.leibniz, deriv_two, deriv_I, smul_eq_mul, mul_zero, add_zero, zero_add] at ht
    apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [ht]
    ring
  · intro z hz h0 hc
    exact weight_li2 (ξ := Units.mk0 z h0) hc
      (hD (block_geometric_of_mt hp hg (ξ := Units.mk0 z h0) hz))

theorem prime_velocity_of_geometric (hp : MTPaths) (hg : MTGeo) (ho : OneGeometric)
    (hb : AlgebraicIndependent qbar base) (p : Nat.Primes) :
    ∃ E : CDer, PrimeVelocity p E := by
  obtain ⟨D, hD⟩ := exists_primeDirection hb p
  obtain ⟨E, hE⟩ := WeightVelocity.exists_of_generic geometric_generic.toIsGeneric (-2) D
  have he : PrimeDirection p E :=
    project_direction hD fun r => hE (ho _ _ _ _ (isOneMotivic_kummer (primeLog_mem_logSpace r)))
  refine ⟨E, he, ?_⟩
  intro z hz h0 hc
  let ξ := Units.mk0 z h0
  exact derivative_li2 (ξ := ξ) hc (hE (block_geometric_of_mt hp hg hz)) he.1

theorem prime_action_of_geometric (hp : MTPaths) (hg : MTGeo) (ho : OneGeometric)
    (hb : AlgebraicIndependent qbar base) (p : Nat.Primes) :
    ∃ E : CDer, PrimeAction p E := by
  obtain ⟨E,he⟩ := prime_velocity_of_geometric hp hg ho hb p
  exact ⟨E,he.toAction⟩

end Li2Project
