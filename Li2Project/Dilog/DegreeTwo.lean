module

public import Li2Project.Bridge.Projections
public import Li2Project.Dilog.Roots
public import Li2Project.Orbit.RootStep
public import Li2Project.Conditional.Symbol
import Li2Project.Bridge.Curves
import Li2Project.Bridge.PeriodValues
import Li2Project.Orbit.Derivations

/-! Rational symbol coordinates can be realized by derivations killing
the one-motive field and all depth-one polylogarithms of order ≥ 2 at
roots of unity, simultaneously. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence Curves MixedTate MumfordTate
open IntermediateField Period Complex

attribute [local instance] Bridge.freeLine

def rootPolylogs : Set ℂ :=
  {x | ∃ (d : ℕ) (ξ : ℂˣ), IsOfFinOrder ξ ∧ pathLi (d+1) ξ = x}

/-- All orders ≥ 2 and all roots of unity, over the field of one-motive periods. -/
def cyclotomicPolylogField : IntermediateField qbar ℂ :=
  F1 ⊔ adjoin qbar rootPolylogs

theorem F1_le_cyclotomic : F1 ≤ cyclotomicPolylogField := le_sup_left

theorem pathLi_mem_cyclotomic (d : ℕ) {ξ : ℂˣ} (hf : IsOfFinOrder ξ) :
    pathLi (d+1) ξ ∈ cyclotomicPolylogField :=
  (show adjoin qbar _ ≤ cyclotomicPolylogField from le_sup_right)
    (subset_adjoin _ _ ⟨d,ξ,hf,rfl⟩)

variable {z : ℂ} {D E : CDer}

theorem root_li2_mem_cyclotomic (hf : IsOfFinOrder z) : li2 z ∈ cyclotomicPolylogField := by
  have hn := norm_ne_zero_iff.mp (hf.norm_eq_one.trans_ne one_ne_zero)
  let ξ := Units.mk0 z hn
  have hu : IsOfFinOrder ξ := by
    obtain ⟨n,hp,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hp,Units.ext (by rw [Units.val_pow_eq_pow_val]; exact e)⟩
  change li2 ξ ∈ cyclotomicPolylogField
  rw [← root_pathLi_two hu]
  exact pathLi_mem_cyclotomic 0 hu

theorem deriv_root_log (hπ : D piC = 0) (hf : IsOfFinOrder z) : D (log z) = 0 := by
  have hn := norm_ne_zero_iff.mp (hf.norm_eq_one.trans_ne one_ne_zero)
  obtain ⟨n,hp,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have he : exp (n * log z) = exp 0 := by rw [exp_nat_mul, exp_log hn, e, exp_zero]
  have hv := deriv_eq_of_exp_eq hπ he
  rw [D.leibniz, D.map_natCast, smul_zero, add_zero, smul_eq_mul, map_zero] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by exact_mod_cast hp.ne')

theorem LogVelocity.root_fixed (h : LogVelocity D) (hf : IsOfFinOrder z) :
    D (li2 z) = 0 := by
  by_cases h1 : z = 1
  · rw [h1, li2_one]
    exact D.constField.div_mem (D.constField.pow_mem h.pi 2) (D.constField.natCast_mem 6)
  have hn := norm_ne_zero_iff.mp (hf.norm_eq_one.trans_ne one_ne_zero)
  rw [h.off z (root_mem_qbar hf) hn (offCut_of_norm_le_one hf.norm_eq_one.le h1),
    deriv_root_log h.pi hf, zero_mul]

theorem weighted_cyclotomic_projection (hπ : D piC = 0)
    (hr : ∀ z : ℂ, IsOfFinOrder z → D (li2 z) = 0) :
    ∃ E : CDer, cyclotomicPolylogField ≤ E.constField ∧ WeightVelocity HGeometric (-4) D E ∧
      ∀ z : ℂ, z ∈ qbar → D (log z) = 0 →
        ∀ b : Bool, E (branchValue b z) = D (branchValue b z) := by
  obtain ⟨E,h1,hw,he⟩ := degree_two_projection D hπ
  refine ⟨E,sup_le h1 (adjoin_le_iff.mpr ?_),hw,he⟩
  rintro _ ⟨d,ξ,hf,rfl⟩
  have hv := root_val_order hf
  have ha := root_mem_qbar hv
  by_cases hd : d + 1 = 1
  · rw [hd,root_pathLi_two hf]
    exact (he _ ha (deriv_root_log hπ hv) false).trans (hr _ hv)
  exact root_pathLi_zero Bridge.pathConjugates hw ha hf hd

theorem cyclotomic_projection (hπ : D piC = 0)
    (hr : ∀ z : ℂ, IsOfFinOrder z → D (li2 z) = 0) :
    ∃ E : CDer, cyclotomicPolylogField ≤ E.constField ∧
      ∀ z : ℂ, z ∈ qbar → D (log z) = 0 →
        ∀ b : Bool, E (branchValue b z) = D (branchValue b z) := by
  obtain ⟨E,h,_,e⟩ := weighted_cyclotomic_projection hπ hr
  exact ⟨E,h,e⟩

theorem projected_commutator {p r : Nat.Primes} (hd : PrimeVelocity p D) (he : PrimeVelocity r E) :
    ∃ F : CDer, cyclotomicPolylogField ≤ F.constField ∧ WeightVelocity HGeometric (-4) ⁅D,E⁆ F ∧
      ∀ (b : Bool) (q : ℚ), F (ratValue b q) = (liSymbol q (p,r) : ℂ) := by
  have hπ : ⁅D,E⁆ piC = 0 := hd.1.commutator_base he.1 none
  have hr (z : ℂ) (hf : IsOfFinOrder z) : ⁅D,E⁆ (li2 z) = 0 := by
    have vd : LogVelocity D := ⟨hd.1.1,hd.2⟩
    have ve : LogVelocity E := ⟨he.1.1,he.2⟩
    rw [Derivation.commutator_apply,vd.root_fixed hf,ve.root_fixed hf,map_zero,map_zero,sub_zero]
  obtain ⟨F,hf,hw,h⟩ := weighted_cyclotomic_projection hπ hr
  refine ⟨F,hf,hw,fun b q => ?_⟩
  have hl : ⁅D,E⁆ (log q) = 0 := by
    by_cases h0 : q = 0
    · simp [h0]
    exact hd.1.commutator_log he.1 h0
  exact (h _ (qbar.algebraMap_mem q) hl b).trans (hd.toAction.symbol he.toAction b q)

theorem cyclotomic_direction (p r : Nat.Primes) :
    ∃ F : CDer, cyclotomicPolylogField ≤ F.constField ∧
      ∀ (b : Bool) (q : ℚ), F (ratValue b q) = (liSymbol q (p,r) : ℂ) := by
  obtain ⟨D,hd⟩ := prime_velocity p
  obtain ⟨E,he⟩ := prime_velocity r
  obtain ⟨F,hf,_,e⟩ := projected_commutator hd he
  exact ⟨F,hf,e⟩

end Li2Project
