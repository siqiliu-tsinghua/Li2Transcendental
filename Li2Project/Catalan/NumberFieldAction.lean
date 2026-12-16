module

public import Li2Project.Catalan.NumberFieldFrame

/-!
The right action of a number-field path vertex after projection to ℤ₂
is exactly the previously computed action. This uses the morphism back
to the rational punctured line and all finite étale covers there.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Arithmetic
open OAI.NumberTheory.Transcendence Curves Matrix
open Paths Magnus Etale

variable (K : IntermediateField ℚ ℂ)

theorem restrict_chart : ∃ φ : RingX →+* (L K).R, ∀ z : Cpx K, ∀ u : RingX,
    chart (proj K z) u = z (φ u) := by
  let f := (algebraMap K (L K).R).comp (algebraMap ℚ K)
  have hf (i : Bool) : f (points i) = algebraMap K (L K).R (punctures K i) := by
    cases i <;> simp
  have hu (i : Bool) : IsUnit ((L K).t - f (points i)) := by
    rw [hf]
    exact (poleUnit (punctures K) i).isUnit
  let φ := polePt points f (L K).t hu
  refine ⟨φ.toRingHom, fun z u => ?_⟩
  let a : Etale.variety := ⟨z.toRingHom.comp φ.toRingHom, fun r => by
    change z (φ (algebraMap ℚ RingX r)) = _
    rw [φ.commutes]
    change z (algebraMap K (L K).R (algebraMap ℚ K r)) = _
    rw [z.commutes]
    simp⟩
  have he : chart (proj K z) = a := by
    apply Line.sol_ext Etale.line
    rw [chart_t]
    change _ = z (φ Etale.line.t)
    rw [show φ Etale.line.t = (L K).t from polePt_t points f _ hu]
    rfl
  exact congrArg (fun b : Etale.variety => b u) he

variable {K} {σ : Gal(ℂ/ℚ)} [FreeLine] [CurveTopo] [Curves.Perfect] (hi : Complex.I ∈ K)

abbrev projectPath (p : ProPath (F hi).xc (F hi).yc) : ProPath x y :=
  (p.map (proj K)).cast (frame_x hi).symm (frame_y hi).symm

theorem project_rel {p q : ProPath (F hi).xc (F hi).yc} (h : ProPath.GalRel σ p q) :
    Etale.Rel σ (projectPath hi p) (projectPath hi q) := by
  obtain ⟨φ,hφ⟩ := restrict_chart K
  let f := (chart : C(Paths.X, Etale.variety)).comp (proj K : C(Cpx K, Paths.X))
  have e := h.map (f := f) (f' := f) φ hφ hφ
  unfold Etale.Rel onPath projectPath
  rw [ProPath.map_cast, ProPath.map_cast, ← ProPath.map_comp, ← ProPath.map_comp]
  exact e.cast _ _ _ _

theorem project_words (p : ProPath (F hi).xc (F hi).yc) :
    words (projectPath hi p) = (F hi).b.proBetti ℤ_[2] 2 p := by
  rw [words, projectPath, PathBasis.proBetti_cast]
  have h := (F hi).b.proPush_proBetti (R := ℤ_[2]) (n := 2) positiveBasis
    (.ofContinuousMap (proj K)) p
  rw [PathBasis.proPush_ofContinuousMap] at h
  have e : (F hi).b.push ℤ_[2] 2 positiveBasis (proj K) (F hi).xc (F hi).yc =
      LinearMap.id := positiveBasis.comapHomeo_push (proj K) ℤ_[2] 2 _ _
  rw [e, LinearMap.id_apply] at h
  exact h.symm

variable [ProGalois] [NumberField K]

theorem frame_gal (τ : GK K) (he : galRes σ = τ) :
    (GeneralLinearGroup.map (ZHat.proj Schanuel.Kummer.two) ((V hi).gal τ)).val =
      Series.toMatrix (push σ x y) := by
  have hs : galRes σ ∈ GK K := he.symm ▸ τ.property
  apply (F hi).b.matrix_ext_pro (F hi).xc (F hi).yc
  intro p
  let q := ProPath.gal σ ((F hi).x.conj_extend_fixed hs) ((F hi).y.conj_extend_fixed hs) p
  have h : ProPath.GalRel σ p q := ProPath.galRel ..
  have e := (F hi).b.map_galMatrix_proBetti 2 (F hi).b
    (ZHat.continuous_proj Schanuel.Kummer.two) h
  rw [V, PathFrame.vertex_gal, PathBasis.gal_apply _ _ _ _ _ he, e]
  change ((F hi).b.proBetti ℤ_[2] 2 q).coeff = Series.toMatrix (push σ x y) *ᵥ
    ((F hi).b.proBetti ℤ_[2] 2 p).coeff
  rw [Series.toMatrix_mulVec, ← project_words hi p, ← project_words hi q]
  exact congrArg Series.coeff (push_eval (project_rel hi h)).symm

omit [NumberField K] [CurveTopo] [Curves.Perfect] in
theorem action_power (hs : KummerChoice σ) (n : ℕ) (v : Module₂) :
    push (σ ^ n) x y (bettiChart ℤ_[2] v) = bettiChart ℤ_[2] ((action σ)^[n] v) := by
  have hp (m : ℕ) (p : ProPath x y) : ∃ q : ProPath x y, Etale.Rel (σ ^ m) p q := by
    induction m with
    | zero =>
      rw [pow_zero]
      exact ⟨p, ProPath.GalRel.one _⟩
    | succ m ih =>
      obtain ⟨q,h⟩ := ih
      obtain ⟨r,k⟩ := exists_rel (σ := σ) hs.fixes_negI hs.fixes_I q
      rw [pow_succ']
      exact ⟨r, ProPath.GalRel.mul h k⟩
  induction n with
  | zero =>
    have e : push (σ ^ 0) x y = LinearMap.id := by
      rw [pow_zero]
      exact positiveBasis.proBetti_ext x y (fun p =>
        push_eval (p := p) (q := p) (ProPath.GalRel.one _))
    rw [e, LinearMap.id_apply, Function.iterate_zero_apply]
  | succ n ih =>
    have e : push (σ ^ (n + 1)) x y = (push σ x y).comp (push (σ ^ n) x y) := by
      rw [pow_succ']
      apply positiveBasis.proBetti_ext x y
      intro p
      obtain ⟨q,h⟩ := hp n p
      obtain ⟨r,k⟩ := exists_rel (σ := σ) hs.fixes_negI hs.fixes_I q
      change push (σ * σ ^ n) x y (words p) = push σ x y (push (σ ^ n) x y (words p))
      have hr : Etale.Rel (σ * σ ^ n) p r := ProPath.GalRel.mul h k
      calc
        _ = words r := push_eval hr
        _ = push σ x y (words q) := (push_eval k).symm
        _ = _ := congrArg (push σ x y) (push_eval h).symm
    rw [e, LinearMap.comp_apply, ih, Function.iterate_succ_apply', action_spec]

end Li2Project.Symmetric.Arithmetic
