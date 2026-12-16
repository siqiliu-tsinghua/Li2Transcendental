module

public import Li2Project.Dilog.DegreeTwo
public import Li2Project.Dilog.Rank
public import Li2Project.Arithmetic.PrimeBasis

/-! The rank formula is unchanged by adjoining the one-motive field
and all single polylogarithms of roots of unity, in all orders ≥ 2. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence MixedTate IntermediateField Set

theorem logs_le_F1 : Li2Project.logField ≤ F1 := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨_ | p,rfl⟩
  · exact piC_mem_F1
  · exact log_mem_F1_of_exp (primeLog_mem_logSpace p)

theorem logs_le_cyclotomic : Li2Project.logField ≤ cyclotomicPolylogField :=
  logs_le_F1.trans F1_le_cyclotomic

variable {ι κ : Type*} (q : ι → ℚ) (above : ι → Bool)

theorem cyclotomic_symbol_family :
    SymbolFamily (fun i => ratValue (above i) (q i)) (liSymbol ∘ q)
      Li2Project.logField cyclotomicPolylogField := by
  apply SymbolFamily.of_coordinates
  · intro D h
    exact (rational_symbol_family q above).factor D (logField_le_constField.mpr h)
  · rintro ⟨p,r⟩
    obtain ⟨D,h,e⟩ := cyclotomic_direction p r
    exact ⟨D,h,fun i => e (above i) (q i)⟩

theorem independent_cyclotomic_iff :
    AlgebraicIndependent cyclotomicPolylogField (fun i => ratValue (above i) (q i)) ↔
      LinearIndependent ℚ (liSymbol ∘ q) :=
  (cyclotomic_symbol_family q above).independent_iff logs_le_cyclotomic le_rfl

theorem cyclotomic_prime_basis :
    AlgebraicIndependent cyclotomicPolylogField (fun u => li2 (primeArgument u)) :=
  (independent_cyclotomic_iff primeArgument (fun _ => false)).mpr primeArgument_independent

theorem cyclotomic_reciprocals :
    AlgebraicIndependent cyclotomicPolylogField
      (fun s : OddPrime => li2 (s.val.val : ℂ)⁻¹) := by
  choose u hu he using primeArgument_reciprocal
  have hi : Function.Injective u := fun s t h =>
    Subtype.ext ((hu s).symm.trans ((congrArg (fun x : OrderedPrimes => x.val.2) h).trans (hu t)))
  simpa only [Function.comp_def,he,reciprocal,Rat.cast_inv,Rat.cast_natCast] using
    cyclotomic_prime_basis.comp u hi

variable {F : IntermediateField qbar ℂ} (hlo : Li2Project.logField ≤ F)
  (hhi : F ≤ cyclotomicPolylogField)

include hlo hhi

theorem cyclotomic_trdeg :
    Algebra.trdeg F (adjoin F (range fun i => ratValue (above i) (q i))) =
      Module.rank ℚ (Submodule.span ℚ (range (liSymbol ∘ q))) :=
  (cyclotomic_symbol_family q above).trdeg_eq hlo hhi

theorem cyclotomic_algebraic_iff (s : Set ι) (i : ι) :
    IsAlgebraic (adjoin F ((fun j => ratValue (above j) (q j)) '' s))
      (ratValue (above i) (q i)) ↔
    liSymbol (q i) ∈ Submodule.span ℚ ((liSymbol ∘ q) '' s) :=
  (cyclotomic_symbol_family q above).algebraic_iff hlo hhi s i

theorem cyclotomic_combinations_iff (c : κ → ι →₀ ℚ) :
    AlgebraicIndependent F (fun j =>
      Finsupp.linearCombination ℚ (fun i => ratValue (above i) (q i)) (c j)) ↔
    LinearIndependent ℚ (fun j => Finsupp.linearCombination ℚ (liSymbol ∘ q) (c j)) :=
  ((cyclotomic_symbol_family q above).combinations c).independent_iff hlo hhi

end Li2Project
