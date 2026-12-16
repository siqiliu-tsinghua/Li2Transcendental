module

public import Li2Project.Catalan.TateAction

/-!
Right stability on the entire identity component, for every algebraic
embedding of the 2-adic integers. Polynomial relations on the sum descend
along the same integral Betti change of basis as for the one-parameter orbit.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Arithmetic
open OAI.NumberTheory.Transcendence Curves Schanuel.Kummer Matrix
open Magnus Etale

variable {K : IntermediateField ℚ ℂ}

theorem adjoinTate {P Q : Matrix Index Index ℂ} {a b : ℂ}
    (h : PreservesOver K (entries P) (entries Q))
    (hp : P firstWord firstWord = a) (hq : Q firstWord firstWord = b) :
    PreservesOver K (entries (fromBlocks P 0 0 (a • (1 : Matrix Unit Unit ℂ))))
      (entries (fromBlocks Q 0 0 (b • (1 : Matrix Unit Unit ℂ)))) := by
  let f : TotalEntries → MvPolynomial Entries K
    | (.inl i,.inl j) => MvPolynomial.X (i,j)
    | (.inr _,.inr _) => MvPolynomial.X (firstWord,firstWord)
    | _ => 0
  apply h.coordinates f
  · rintro ⟨i|⟨⟩,j|⟨⟩⟩ <;> simp [f,entries,hp]
  · rintro ⟨i|⟨⟩,j|⟨⟩⟩ <;> simp [f,entries,hq]

variable [FreeLine] [ProGalois] (e : ℤ_[2] →+* ℂ)
variable [CurveTopo] [Curves.Perfect] (hi : Complex.I ∈ K) [NumberField K]

def transformedBy (σ : GK K) : Matrix Index Index ℂ :=
  ((V hi).P * GeneralLinearGroup.map (e.comp (ZHat.proj two)) ((V hi).gal σ)).val

theorem transformedBy_eq (σ : fixI) (τ : GK K) (he : galRes σ.val = τ) :
    transformedBy e hi τ = (V hi).P.val * (Series.toMatrix (push σ.val x y)).map e := by
  rw [← frame_gal hi τ he]
  rfl

theorem columns_action (σ : fixI) (τ : GK K) (he : galRes σ.val = τ) :
    integralColumns (transformedBy e hi τ) integralBasis =
      entries (PB.P.val * pathAction σ e) := by
  funext i
  rw [integralColumns, integralBasis_cast, transformedBy_eq e hi σ τ he,
    ← Matrix.mulVec_mulVec, ← map_column e i.2, ← map_bettiChart, map_mv, ← action_spec,
    map_bettiChart, frame_comparison, Series.coeff_eq, entries, PB_action]

variable [CoverReady False]

include hi in
theorem preserves_arithmetic (d : LoopD.DQual) (σ : fixI) (hσ : galRes σ.val ∈ GK K) :
    PreservesOver K (entries totalP) (entries (totalP * (representation e σ).val)) := by
  let τ : GK K := ⟨_,hσ⟩
  have h : PreservesOver K (entries (V hi).P.val) (entries (transformedBy e hi τ)) :=
    fun p hp => d (V hi) (ready hi) (continuous_gal hi) p hp two e τ
  have h' := h.columns integralBasis
  rw [columns_base,columns_action e hi σ τ rfl] at h'
  rw [total_action]
  exact adjoinTate h' PB_tate (PB_action_tate σ e)

theorem preserves_identityComponent (d : LoopD.DQual)
    {u : GL Total ℂ} (hu : u ∈ arithmeticComponent (representation e)) :
    Preserves (entries totalP) (entries (totalP * u.val)) := by
  apply preserves_component _ _ _ hu
  intro L _ hL
  let H := (GK L).comap (galRes.comp fixI.subtype)
  refine ⟨H, ?_, fun σ hσ => preserves_arithmetic e hL d σ hσ⟩
  exact Subgroup.index_ne_zero_of_finite

theorem preserves_via_component (d : LoopD.DQual)
    {σ : Gal(ℂ/ℚ)} (hs : KummerChoice σ) (t : ℂ) :
    Preserves (entries totalP) (entries (totalP * totalG σ t)) := by
  rw [← GLline_val]
  exact preserves_identityComponent emb d (GLline_mem hs t)

end Li2Project.Symmetric.Arithmetic
