module

public import Li2Project.Dilog.DirichletFamily
public import Li2Project.Dilog.ZetaLog
public import OAI.NumberTheory.Transcendence.MixedTate.MZVOver
import Li2Project.Bridge.PeriodValues
import Li2Project.Algebra.Base

/-! Keep the multiple zeta generators, nontrivial primitive Dirichlet
values, and an arbitrary independent family of rational dilogarithms. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence MixedTate Hoffman IntermediateField Set

def nontrivialL (i : DLIndex.Nontriv) : ℂ := i.val.val

/-- The trivial-character values of admissible parity are odd zeta values,
already included in the first summand. -/
def zetaAndL : (ℕ ⊕ Multi) ⊕ DLIndex.Nontriv → ℂ :=
  Sum.elim genS nontrivialL

theorem genS_adjoin_le : F1.adjoinSet (range genS) ≤ F1 ⊔ mzvField :=
  adjoinSet_le_iff.mpr ⟨le_sup_left, range_subset_iff.mpr fun i =>
    (show mzvField ≤ F1 ⊔ mzvField from le_sup_right) (MZVOver.genS_mem Bridge.hoffmanGenerators i)⟩

theorem zetaAndL_independent : AlgebraicIndependent F1 zetaAndL :=
  ai_sum_iff'.mpr ⟨MZVOver.independent Bridge.mzvOverOne,
    (DirichletOver.nontriv Bridge.dirichletOverOne).mono_base genS_adjoin_le⟩

theorem dirichlet_mem_zetaConstants (i : DLIndex) : i.val ∈ zetaConstants := by
  apply i.val_mem zetaConstants.toSubalgebra
  intro ξ _ hξ
  have hi := i.two_le
  rw [show i.n - 1 = (i.n - 2) + 1 by omega]
  exact pathLi_mem_zetaConstants _ hξ

theorem zetaAndL_mem (i) : zetaAndL i ∈ zetaConstants := by
  cases i with
  | inl j =>
    exact (show mzvField ≤ zetaConstants from le_sup_left) (MZVOver.genS_mem Bridge.hoffmanGenerators j)
  | inr j => exact dirichlet_mem_zetaConstants j.val

theorem zetaAndL_adjoin_le : F1.adjoinSet (range zetaAndL) ≤ zetaPolylogField :=
  adjoinSet_le_iff.mpr ⟨F1_le_cyclotomic.trans cyclotomic_le_zeta,
    range_subset_iff.mpr fun i => zetaConstants_le (zetaAndL_mem i)⟩

theorem zetaAndL_with_symbols_iff {ι : Type*} (q : ι → ℚ) (above : ι → Bool) :
    AlgebraicIndependent F1 (Sum.elim zetaAndL (fun i => ratValue (above i) (q i))) ↔
      LinearIndependent ℚ (liSymbol ∘ q) := by
  rw [ai_sum_iff', and_iff_right zetaAndL_independent]
  exact (zeta_symbol_family q above).independent_iff
    (logs_le_F1.trans (le_adjoinSet ..)) zetaAndL_adjoin_le

theorem zetaAndL_prime_basis :
    AlgebraicIndependent F1 (Sum.elim zetaAndL (fun u => li2 (primeArgument u))) :=
  (zetaAndL_with_symbols_iff primeArgument (fun _ => false)).mpr primeArgument_independent

theorem zetaAndL_reciprocals :
    AlgebraicIndependent F1
      (Sum.elim zetaAndL (fun s : OddPrime => li2 (s.val.val : ℂ)⁻¹)) :=
  ai_sum_iff'.mpr ⟨zetaAndL_independent,zeta_reciprocals.mono_base zetaAndL_adjoin_le⟩

theorem zetaAndL_with_base :
    AlgebraicIndependent qbar (Sum.elim base
      (Sum.elim zetaAndL (fun u => li2 (primeArgument u)))) :=
  ai_sum_iff.mpr ⟨base_independent,zetaAndL_prime_basis.mono_base logs_le_F1⟩

/-- Each algebraic argument supplies one logarithm or dilogarithm.
The other coordinates include π, ζ(3), the remaining Hoffman generators
and the nontrivial primitive L-values, in particular Catalan's constant. -/
theorem zetaAndL_with_logOrDilog {ι : Type*} {z : ι → ℂ}
    (hz : ∀ i, IsAlgebraic ℚ (z i)) (hm : MultiplicativelyIndependent z)
    (kind : ι → Option Bool) :
    AlgebraicIndependent qbar (Sum.elim (fun _ : Unit => piC)
      (Sum.elim zetaAndL fun i => logOrDilog (kind i) (z i))) := by
  have h1 : adjoin qbar (range fun _ : Unit => piC) ≤ F1 :=
    adjoin_le_iff.mpr (range_subset_iff.mpr fun _ => piC_mem_F1)
  have h2 : adjoin qbar (range fun _ : Unit => piC) ≤ zetaConstants :=
    adjoin_le_iff.mpr (range_subset_iff.mpr fun _ => pi_mem_zetaConstants)
  refine ai_sum_iff.mpr ⟨algebraicIndependent_unique_type_iff.mpr piC_transcendental,
    ai_sum_iff'.mpr ⟨zetaAndL_independent.mono_base h1,?_⟩⟩
  exact (independent_over_zetaConstants hz hm kind).mono_base
    (adjoinSet_le_iff.mpr ⟨h2,range_subset_iff.mpr zetaAndL_mem⟩)

end Li2Project
