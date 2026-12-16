module

public import Li2Project.Catalan.BettiBasis
public import Li2Project.Catalan.KummerParity
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Line

/-!
The two-punctured affine line over ℚ. Transport the finite-étale Galois
relation through its complex points. The linear action is the upstream
profinite push on the truncated Betti algebra, in the original path basis.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Etale
open OAI.NumberTheory.Transcendence Curves
open Paths Magnus

def points : Bool ↪ ℚ where
  toFun i := if i then 1 else 0
  inj' := by intro i j; cases i <;> cases j <;> simp

abbrev line := poleLine points
abbrev RingX := line.R
abbrev variety := Sol (algebraMap ℚ ℂ) RingX

@[simp] theorem points_zero : points false = 0 := rfl
@[simp] theorem points_one : points true = 1 := rfl

@[simp] theorem points_complex (i : Bool) :
    algebraMap ℚ ℂ (points i) = poles i := by cases i <;> simp

def chart : Paths.X ≃ₜ variety where
  toFun z := polePt points (algebraMap ℚ ℂ) z (fun i => by
    rw [points_complex]
    exact (sub_ne_zero.mpr (ne_pole _ z i)).isUnit)
  invFun a := ⟨a line.t, (mem_poleDomain ..).mpr fun i => by
    rw [← points_complex]
    exact sub_ne_zero.mp (isUnit_t_sub points a i).ne_zero⟩
  left_inv _ := Subtype.ext (polePt_t ..)
  right_inv _ := Line.sol_ext line (polePt_t ..)
  continuous_invFun := (Sol.continuous_apply _).subtype_mk _
  continuous_toFun := by
    have h : Topology.IsOpenEmbedding (fun a : variety => a line.t) :=
      (Sol.polynomialHomeo (algebraMap ℚ ℂ)).isOpenEmbedding.comp
        (Sol.isOpenEmbedding_restrict_away _ line.d)
    rw [h.isInducing.continuous_iff]
    exact (continuous_subtype_val : Continuous (Subtype.val : Paths.X → ℂ)).congr
      (fun z => (polePt_t points (algebraMap ℚ ℂ) z.val _).symm)

@[simp] theorem chart_t (z : Paths.X) : chart z line.t = z :=
  congrArg Subtype.val (chart.symm_apply_apply z)

@[simp] theorem coe_chart_symm (a : variety) : (chart.symm a : ℂ) = a line.t := rfl

def unit (i : Bool) : RingX := poleUnit points i

theorem unit_isUnit (i : Bool) : IsUnit (unit i) := (poleUnit points i).isUnit

@[simp] theorem chart_unit (z : Paths.X) (i : Bool) :
    chart z (unit i) = (z : ℂ) - poles i := by
  rw [unit, poleUnit_val, map_sub, Sol.commutes, points_complex]
  exact congrArg (· - poles i) (chart_t z)

variable {σ : Gal(ℂ/ℚ)} {a b c : Paths.X}

theorem chart_fixed (ha : σ (a : ℂ) = a) : Sol.Conj σ (chart a) (chart a) := by
  have he : Sol.conj σ (fun r => σ.commutes r) (chart a) = chart a :=
    Line.sol_ext line (by rw [Sol.conj_apply, chart_t, ha])
  intro u
  exact congrArg (fun f : variety => f u) he

def onPath (p : ProPath a b) := p.map (chart : C(Paths.X, variety))

def Rel (σ : Gal(ℂ/ℚ)) (p q : ProPath a b) : Prop :=
  ProPath.GalRel σ (onPath p) (onPath q)

theorem Rel.trans {p q : ProPath a b} {r s : ProPath b c}
    (h : Rel σ p q) (h' : Rel σ r s) : Rel σ (p.trans r) (q.trans s) := by
  simp only [Rel, onPath, ProPath.map_trans]
  exact ProPath.GalRel.trans h h'

theorem Rel.symm {p q : ProPath a b} (h : Rel σ p q) : Rel σ p.symm q.symm := by
  simp only [Rel, onPath, ProPath.map_symm]
  exact ProPath.GalRel.symm h

/-- Naturality for an algebraic self-map of the punctured line. -/
theorem Rel.map {p q : ProPath a b} (h : Rel σ p q) (f : C(Paths.X, Paths.X))
    (φ : RingX →ₐ[ℚ] RingX)
    (hφ : ∀ a, chart (f a) line.t = chart a (φ line.t)) :
    Rel σ (p.map f) (q.map f) := by
  let F := (chart : C(Paths.X, variety)).comp
    (f.comp (chart.symm : C(variety, Paths.X)))
  have hf (u : variety) (r : RingX) : F u r = u (φ.toRingHom r) := by
    have he : F u = u.comp φ := by
      apply Line.sol_ext line
      change chart (f (chart.symm u)) line.t = u (φ line.t)
      rw [hφ, chart.apply_symm_apply]
    rw [he]; rfl
  have e (r : ProPath a b) :
      onPath (r.map f) = ((onPath r).map F).cast
        (show chart (f a) = F (chart a) by simp [F])
        (show chart (f b) = F (chart b) by simp [F]) := by
    unfold onPath
    rw [← ProPath.map_comp, ← ProPath.map_comp]
    exact ProPath.map_congr _ (by intro z; simp [F])
  unfold Rel
  rw [e, e]
  exact (ProPath.GalRel.map h φ.toRingHom hf hf).cast _ _ _ _

variable [ProGalois]

theorem exists_rel (ha : σ (a : ℂ) = a) (hb : σ (b : ℂ) = b) (p : ProPath a b) :
    ∃ q : ProPath a b, Rel σ p q := by
  let e := ProPath.congr chart a b
  obtain ⟨q,hq⟩ := e.surjective (ProPath.gal σ (chart_fixed ha) (chart_fixed hb) (onPath p))
  refine ⟨q, ?_⟩
  change ProPath.GalRel σ (onPath p) (e q)
  rw [hq]
  exact ProPath.galRel ..

def gmap (σ : Gal(ℂ/ℚ)) :
    ProPathMap (chart.symm ∘ (Sol.conj σ (fun r : ℚ => σ.commutes r)) ∘ chart) :=
  (ProPathMap.ofContinuousMap (chart.symm : C(variety, Paths.X))).comp
    ((ProPathMap.gal σ (fun r : ℚ => σ.commutes r)).comp
      (ProPathMap.ofContinuousMap (chart : C(Paths.X, variety))))

variable [FreeLine]

def words (p : ProPath a b) : M ℤ_[2] := positiveBasis.proBetti ℤ_[2] 2 p

def push (σ : Gal(ℂ/ℚ)) (a b : Paths.X) : M ℤ_[2] →ₗ[ℤ_[2]] M ℤ_[2] :=
  positiveBasis.proPush ℤ_[2] 2 positiveBasis (gmap σ) a b

theorem push_eval {p q : ProPath a b} (h : Rel σ p q) :
    push σ a b (words p) = words q := by
  change ProPath.GalRel σ (onPath p) (onPath q) at h
  let e := Sol.conj (A := RingX) σ (fun r : ℚ => σ.commutes r)
  have hx : e (chart a) = chart a := h.source.conj_eq
  have hy : e (chart b) = chart b := h.target.conj_eq
  have he : (ProPathMap.gal (A := RingX) σ (fun r : ℚ => σ.commutes r)).map (onPath p) =
      (onPath q).cast hx hy :=
    (ProPath.galRel ..).unique (h.cast rfl rfl hx hy)
  rw [push, words, PathBasis.proPush_proBetti, words]
  simp only [gmap, ProPathMap.comp_map, ProPathMap.ofContinuousMap_map]
  unfold onPath at he
  erw [he, ProPath.map_cast, PathBasis.proBetti_cast,
    ProPath.map_leftInverse (f := (chart : C(Paths.X, variety)))
      (g := (chart.symm : C(variety, Paths.X))) chart.left_inv,
    PathBasis.proBetti_cast]

theorem push_mul (σ : Gal(ℂ/ℚ)) (a b c : Paths.X) (u v : M ℤ_[2]) :
    push σ a c (u * v) = push σ b c u * push σ a b v :=
  positiveBasis.proPush_mul ..

@[simp] theorem push_one (σ : Gal(ℂ/ℚ)) (a : Paths.X) : push σ a a 1 = 1 :=
  positiveBasis.proPush_one ..

theorem push_nil (σ : Gal(ℂ/ℚ)) (a b : Paths.X) (v : M ℤ_[2]) :
    push σ a b v [] = v [] := by
  rw [← Series.aug_apply, ← Series.aug_apply, push, PathBasis.aug_proPush]

end Li2Project.Symmetric.Etale
