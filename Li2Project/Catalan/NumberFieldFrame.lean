module

public import Li2Project.Catalan.PathComparison
public import Li2Project.Catalan.Transport
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Systems
public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Qual
public import OAI.NumberTheory.Transcendence.Shared.DenseNF

/-!
The ordinary path system over any number field containing i. Use the
trivial cover of the line with punctures 0 and 1. The scalar extension of
the chosen punctures is definitionally the complex pair Paths.poles.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Arithmetic
open OAI.NumberTheory.Transcendence Curves Matrix
open Paths Magnus

variable (K : IntermediateField ℚ ℂ)

def punctures : Bool ↪ K where
  toFun i := ⟨poles i, by cases i <;> simp⟩
  inj' := fun _ _ h => poles.injective (congrArg Subtype.val h)

@[simp] theorem punctures_zero : punctures K false = 0 := rfl
@[simp] theorem punctures_one : punctures K true = 1 := rfl

theorem punctures_coe : poleMap (punctures K) (algebraMap K ℂ) = poles := rfl

abbrev L := poleLine (punctures K)
abbrev Cpx := Sol (algebraMap K ℂ) (L K).R
abbrev pt := Sol (RingHom.id K) (L K).R
def proj : Cpx K ≃ₜ Paths.X := poleEquiv (punctures K) (algebraMap K ℂ)

theorem point_exists (z : Paths.X) (hz : (z : ℂ) ∈ K) :
    ∃ u : pt K, proj K (u.extend (algebraMap K ℂ)) = z :=
  exists_polePt (punctures K) (ι := algebraMap K ℂ) (z := z) ⟨⟨_,hz⟩,rfl⟩

variable [FreeLine] [CurveTopo] [Perfect]

def frame (hi : Complex.I ∈ K) : PathFrame K (L K).R Bool where
  x := (point_exists K x (K.neg_mem hi)).choose
  y := (point_exists K y hi).choose
  b := positiveBasis.comapHomeo (proj K)
  ω := poleDlog (punctures K)
  basis := poleDlog_basis (punctures K) (algebraMap K ℂ)

variable {K} (hi : Complex.I ∈ K)

def F := frame K hi
def V : Drive.Vertex K Index := (F hi).vertex 2

theorem frame_x : proj K (F hi).xc = x :=
  (point_exists K x (K.neg_mem hi)).choose_spec

theorem frame_y : proj K (F hi).yc = y := (point_exists K y hi).choose_spec

theorem frame_path (p : πpath (F hi).xc (F hi).yc) :
    (V hi).P.val *ᵥ (positiveBasis.betti ℂ 2 (p.map (proj K))).coeff =
      (hol (p.map (proj K))).coeff := by
  have e := (F hi).b.compGL_betti (F hi).basis 2 p
  exact e.trans (congrArg Series.coeff (poleHolonomy_map (punctures K) p (.fin 2)).symm)

theorem frame_matrix :
    (V hi).P.val =
      Series.toMatrix (positiveBasis.comparison 2 (poleForm poles) x y) := by
  have h : (V hi).P.val = Series.toMatrix (positiveBasis.comparison 2 (poleForm poles)
      (proj K (F hi).xc) (proj K (F hi).yc)) := by
    apply positiveBasis.matrix_ext (proj K (F hi).xc) (proj K (F hi).yc)
    intro p
    obtain ⟨q, rfl⟩ := (PathBasis.viaHomeo (proj K) (F hi).xc (F hi).yc).surjective p
    rw [Series.toMatrix_mulVec, PathBasis.comparison_betti]
    exact frame_path hi q
  rwa [frame_x, frame_y] at h

theorem frame_comparison (v : M ℂ) :
    (V hi).P.val *ᵥ (bettiChart ℂ v).coeff = (comparison v).coeff := by
  rw [frame_matrix, Series.toMatrix_mulVec]
  rfl

variable [NumberField K] [ProGalois]

theorem continuous_gal : Continuous (V hi).gal := (F hi).continuous_gal 2

omit [ProGalois] in
theorem ready [CoverReady False] : (V hi).Ready False :=
  CoverReady.ready (dense_of_I_mem hi) (Cover.unit (L K)) (F hi) 2

end Li2Project.Symmetric.Arithmetic
