module

public import Li2Project.Dilog.Cyclotomic
public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Proof
import Li2Project.Bridge.PeriodValues
import Li2Project.Catalan.Value
import Li2Project.Algebra.Base

/-! Joint independence of the rational symbol basis and every primitive
Dirichlet L-value of opposite parity in the upstream index. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence MixedTate IntermediateField Set

theorem dirichlet_mem_cyclotomic (i : DLIndex) : i.val ∈ cyclotomicPolylogField := by
  apply i.val_mem cyclotomicPolylogField.toSubalgebra
  intro ξ _ hξ
  have hi := i.two_le
  rw [show i.n - 1 = (i.n - 2) + 1 by omega]
  exact pathLi_mem_cyclotomic _ hξ

theorem catalan_mem_cyclotomic : (catalan : ℂ) ∈ cyclotomicPolylogField := by
  rw [← catalan_L_value]
  exact dirichlet_mem_cyclotomic _

theorem pairLogsField_le_cyclotomic : pairLogsField ≤ cyclotomicPolylogField := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨(_ | p),rfl⟩
  · rename_i i
    cases i
    · exact F1_le_cyclotomic piC_mem_F1
    · exact catalan_mem_cyclotomic
  · exact logs_le_cyclotomic (subset_adjoin qbar _ (mem_range_self (some p)))

theorem dirichlet_adjoin_le : F1.adjoinSet (range DLIndex.val) ≤ cyclotomicPolylogField :=
  adjoinSet_le_iff.mpr ⟨F1_le_cyclotomic,range_subset_iff.mpr dirichlet_mem_cyclotomic⟩

theorem dirichlet_reciprocals :
    AlgebraicIndependent F1 (Sum.elim DLIndex.val
      (fun s : OddPrime => li2 (s.val.val : ℂ)⁻¹)) :=
  ai_sum_iff'.mpr ⟨DirichletOver.all Bridge.dirichletOverOne,
    cyclotomic_reciprocals.mono_base dirichlet_adjoin_le⟩

theorem dirichlet_prime_basis :
    AlgebraicIndependent F1 (Sum.elim DLIndex.val
      (fun u => li2 (primeArgument u))) :=
  ai_sum_iff'.mpr ⟨DirichletOver.all Bridge.dirichletOverOne,
    cyclotomic_prime_basis.mono_base dirichlet_adjoin_le⟩

theorem dirichlet_with_symbols_iff {ι : Type*} (q : ι → ℚ) (above : ι → Bool) :
    AlgebraicIndependent F1
      (Sum.elim DLIndex.val fun i => ratValue (above i) (q i)) ↔
    LinearIndependent ℚ (liSymbol ∘ q) := by
  rw [ai_sum_iff', and_iff_right (DirichletOver.all Bridge.dirichletOverOne)]
  exact (cyclotomic_symbol_family q above).independent_iff
    (logs_le_F1.trans (le_adjoinSet ..)) dirichlet_adjoin_le

theorem dirichlet_with_base :
    AlgebraicIndependent qbar (Sum.elim base (Sum.elim DLIndex.val
      (fun u => li2 (primeArgument u)))) :=
  ai_sum_iff.mpr ⟨base_independent,dirichlet_prime_basis.mono_base logs_le_F1⟩

end Li2Project
