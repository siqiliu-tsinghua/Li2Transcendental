module

public import Li2Project.Rank.Velocity
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Coda
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated

/-! One linear functional for all ordinary paths over a totally complex
number field whose period matrices are the same at all embeddings. -/

@[expose] public noncomputable section

namespace Li2Project.Rank
open CategoryTheory NumberField
open OAI.NumberTheory.Transcendence MixedTate Groups MT PathSpan Curves MumfordTate DAgm

variable {k J : Type} [Field k]
variable {n : Type} [Fintype n] [DecidableEq n]

def observed (d : ObsData k J) (P : TMatrix n) (i j : n) : Table J :=
  fun t => (d.obs (fun _ => P) (.low t.1) * d.obs (fun _ => P) (.low t.2)) i j

def PathLaw (D : CDer) (d : ObsData k J) (Φ : Table J →ₗ[ℂ] ℂ) : Prop :=
  ∀ (c : Config k) (P : TMatrix (Word c.α 2)),
    (∀ s, IsPathMatrix (c.poles s) (c.source s) (c.target s) 2 P) →
      ∀ i j, P.deg i = 2 → P.deg j = 0 → P.logSV i j = 0 →
        Φ (observed d P i j) = P.toSys.velocityR D i j

private abbrev fixedGlyph (k : Type) [Field k] (P : TMatrix n) : Glyph k :=
  ⟨.of n, P.deg, fun _ => P, fun _ => rfl⟩

attribute [local instance] Ensemble.tc Ensemble.facts Ensemble.cont Ensemble.compare

variable [NumberField k] [Ensemble]

private theorem path_contains (s : k →+* ℂ) (c : Config k) (P : TMatrix (Word c.α 2))
    (hp : ∀ t, IsPathMatrix (c.poles t) (c.source t) (c.target t) 2 P) :
    (perform s).Contains (fixedGlyph k P) := by
  obtain ⟨d, a⟩ := Ensemble.path ⟨s⟩ c.p c.src c.tgt c.src_ne c.tgt_ne 2
  choose f e p using fun t => a t P (hp t)
  let x : Pack (pathObj c 2).stripped 0 :=
    ⟨.of _, f, fun t u => (e t).trans (e u).symm⟩
  exact ⟨_, isMT_iff.mp (path_ok c 2), ⟨(Arch.cellIso 0 x (Iso.refl _) ≪≫ Folio.congr p).symm⟩⟩

omit [Ensemble] in
private theorem for_score [IsTotallyComplex k] (A : Score k)
    (upper : A.Upper (Fintype.card (InfinitePlace k))) (ku : A.Kummer)
    (rich : A.PathRich) (sp : SpanningTheorem) (D : CDer) :
    ∃ (I : Type) (d : ObsData k I) (Φ : Table I →ₗ[ℂ] ℂ),
      ∀ (G : Glyph k), A.Contains G → ∀ (i j : G.n), G.deg i = 2 → G.deg j = 0 →
        (∀ v, G.obs d (.high v 0) i j = 0) →
        Φ (twoLow d G i j) = (G.tm A.s).toSys.velocityR D i j := by
  have := A.clear_of_upper upper
  obtain ⟨I, d, e, d', gen⟩ := sharp_exists A.s
  have sat : (A.ink d').Saturated :=
    Ink.saturate upper.ext_bound (A.detects ku d' e)
      (A.spans RSys.Pred.tensorClosed_top trivial sp rich (fun _ _ _ _ => trivial) gen).probes
  exact ⟨I, d, velocity_response D A d' sat⟩

theorem path_law [IsTotallyComplex k] (s : k →+* ℂ) (D : CDer) :
    ∃ (I : Type) (d : ObsData k I) (Φ : Table I →ₗ[ℂ] ℂ), PathLaw D d Φ := by
  obtain ⟨I, d, Φ, hΦ⟩ := for_score (perform s) (KStage.upper k)
    (perform_kummer s Ensemble.logs) (perform_rich s Ensemble.path) Ensemble.spanning D
  refine ⟨I, d, Φ, ?_⟩
  intro c P hp i j hi hj h
  apply hΦ _ (path_contains s c P hp) i j hi hj
  intro r
  change d.obs (fun _ => P) (.high r 0) i j = 0
  rw [d.obs_high, h, ite_self]

end Li2Project.Rank
