module

public import Li2Project.Dilog.Cyclotomic
public import Li2Project.Orbit.ZetaMatrices
import Li2Project.Bridge.Curves
import Li2Project.Bridge.PeriodValues
import Li2Project.Algebra.Base

/-! Two base fields. A logarithmic direction can fix π, every multiple
zeta value and every cyclotomic polylogarithm of order ≥ 2. The
commutator projection can also fix all one-motive periods. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence MixedTate Curves MumfordTate
open IntermediateField Period Set

attribute [local instance] Bridge.freeLine

def zetaConstants : IntermediateField qbar ℂ :=
  mzvField ⊔ adjoin qbar (insert piC rootPolylogs)

def zetaPolylogField : IntermediateField qbar ℂ := cyclotomicPolylogField ⊔ mzvField

theorem cyclotomic_le_zeta : cyclotomicPolylogField ≤ zetaPolylogField := le_sup_left

theorem F1_mzv_le_zeta : F1 ⊔ mzvField ≤ zetaPolylogField :=
  sup_le_sup_right F1_le_cyclotomic _

theorem logs_le_zeta : Li2Project.logField ≤ zetaPolylogField :=
  logs_le_cyclotomic.trans cyclotomic_le_zeta

theorem pi_mem_zetaConstants : piC ∈ zetaConstants :=
  (show adjoin qbar (insert piC rootPolylogs) ≤ zetaConstants from le_sup_right)
    (subset_adjoin _ _ (mem_insert _ _))

theorem pathLi_mem_zetaConstants (d : ℕ) {ξ : ℂˣ} (hf : IsOfFinOrder ξ) :
    pathLi (d+1) ξ ∈ zetaConstants :=
  (show adjoin qbar (insert piC rootPolylogs) ≤ zetaConstants from le_sup_right)
    (subset_adjoin _ _ (.inr ⟨d,ξ,hf,rfl⟩))

theorem zetaConstants_le : zetaConstants ≤ zetaPolylogField := by
  refine sup_le le_sup_right (adjoin_le_iff.mpr ?_)
  rintro _ (rfl | ⟨d,ξ,hf,rfl⟩)
  · exact cyclotomic_le_zeta (F1_le_cyclotomic piC_mem_F1)
  · exact cyclotomic_le_zeta (pathLi_mem_cyclotomic d hf)

theorem zeta_log_projection (D : CDer) (hπ : D piC = 0) :
    ∃ E : CDer, LogVelocity E ∧ FixesZetaMatrices E ∧ zetaConstants ≤ E.constField ∧
      ∀ x : ℂ, Complex.exp x ∈ qbar → E x = D x := by
  obtain ⟨E,hv,hw,he⟩ := weighted_log_projection D hπ
  have hm := zeta_matrices_fixed Bridge.pathConjugates hπ hw
  refine ⟨E,hv,hm,sup_le (hm.mzv Bridge.hoffmanRealization) (adjoin_le_iff.mpr ?_),he⟩
  rintro _ (rfl | ⟨d,ξ,hf,rfl⟩)
  · exact hv.pi
  · exact log_root_pathLi_zero Bridge.pathConjugates hw (root_mem_qbar (root_val_order hf)) hf d

theorem zeta_prime_velocity (p : Nat.Primes) :
    ∃ E : CDer, PrimeVelocity p E ∧ FixesZetaMatrices E ∧ zetaConstants ≤ E.constField := by
  obtain ⟨D,hd⟩ := exists_primeDirection base_independent p
  obtain ⟨E,he,hm,hc,hl⟩ := zeta_log_projection D hd.1
  exact ⟨E,⟨⟨he.pi,fun r =>
    (hl _ (primeLog_mem_logSpace r)).trans (hd.2 r)⟩,he.off⟩,hm,hc⟩

theorem zeta_direction (p r : Nat.Primes) :
    ∃ F : CDer, zetaPolylogField ≤ F.constField ∧
      ∀ (b : Bool) (q : ℚ), F (ratValue b q) = (liSymbol q (p,r) : ℂ) := by
  obtain ⟨D,hd,md,_⟩ := zeta_prime_velocity p
  obtain ⟨E,he,me,_⟩ := zeta_prime_velocity r
  obtain ⟨F,hf,hw,h⟩ := projected_commutator hd he
  have hm := (md.commutator me).project Bridge.pathConjugates hw
  exact ⟨F,sup_le hf (hm.mzv Bridge.hoffmanRealization),h⟩

variable {ι : Type*} (q : ι → ℚ) (above : ι → Bool)

theorem zeta_symbol_family :
    SymbolFamily (fun i => ratValue (above i) (q i)) (liSymbol ∘ q)
      Li2Project.logField zetaPolylogField := by
  apply SymbolFamily.of_coordinates
  · intro D h
    exact (rational_symbol_family q above).factor D (logField_le_constField.mpr h)
  · rintro ⟨p,r⟩
    obtain ⟨D,h,e⟩ := zeta_direction p r
    exact ⟨D,h,fun i => e (above i) (q i)⟩

theorem zeta_trdeg {F : IntermediateField qbar ℂ} (hlo : Li2Project.logField ≤ F)
    (hhi : F ≤ zetaPolylogField) :
    Algebra.trdeg F (adjoin F (range fun i => ratValue (above i) (q i))) =
      Module.rank ℚ (Submodule.span ℚ (range (liSymbol ∘ q))) :=
  (zeta_symbol_family q above).trdeg_eq hlo hhi

theorem zeta_independent_iff :
    AlgebraicIndependent zetaPolylogField (fun i => ratValue (above i) (q i)) ↔
      LinearIndependent ℚ (liSymbol ∘ q) :=
  (zeta_symbol_family q above).independent_iff logs_le_zeta le_rfl

theorem zeta_prime_basis :
    AlgebraicIndependent zetaPolylogField (fun u => li2 (primeArgument u)) :=
  (zeta_independent_iff primeArgument (fun _ => false)).mpr primeArgument_independent

theorem zeta_reciprocals :
    AlgebraicIndependent zetaPolylogField (fun s : OddPrime => li2 (s.val.val : ℂ)⁻¹) := by
  have h := (independent_cyclotomic_iff reciprocal (fun _ => false)).mp
    (by simpa [ratValue,reciprocal] using cyclotomic_reciprocals)
  simpa [ratValue,reciprocal] using (zeta_independent_iff reciprocal (fun _ => false)).mpr h

end Li2Project
