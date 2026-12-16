module

public import Li2Project.Catalan.ComplexAction
public import Li2Project.Orbit.Matrix
public import Li2Project.Orbit.Descent

/-!
Right stability for all entries of the actual path matrix, over the
algebraic numbers. The integral change of basis works over every field.
The powers fixing a given coefficient field are Zariski dense in the line.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Arithmetic
open OAI.NumberTheory.Transcendence Curves Matrix
open Magnus Etale

variable [FreeLine]

def integralBasis (j : Index) : Index → ℤ := (bettiChart ℤ (column ℤ j)).coeff

theorem integralBasis_cast (j : Index) :
    (fun i => (integralBasis j i : ℂ)) = (bettiChart ℂ (column ℂ j)).coeff := by
  have h := map_bettiChart (Int.castRingHom ℂ) (column ℤ j)
  rw [map_column] at h
  rw [← h]
  funext i
  simp [integralBasis]

theorem PB_entry (v w : Index) :
    PB.P.val v w = comparison (column ℂ w) v.val :=
  Series.toMatrix_apply _ _ _

variable [ProGalois] {σ : Gal(ℂ/ℚ)}

def orbit (σ : Gal(ℂ/ℚ)) (t : ℂ) (e : Entries) : ℂ :=
  comparison (complexAction σ t (column ℂ e.2)) e.1.val

def direction (σ : Gal(ℂ/ℚ)) (e : Entries) : ℂ :=
  offset (emb (baseShift σ)) (emb (radialShift σ)) (column ℂ e.2) *
    comparison (skew ℂ) e.1.val

theorem orbit_linear (σ : Gal(ℂ/ℚ)) (t : ℂ) :
    orbit σ t = fun e => entries PB.P.val e + t * direction σ e := by
  funext e
  rw [orbit, complexAction, shear_apply, map_add, map_smul, Series.add_apply, Series.smul_apply,
    smul_eq_mul, direction, entries, PB_entry, offset, offset]
  ring

section
variable [CurveTopo] [Curves.Perfect] {K : IntermediateField ℚ ℂ} (hi : Complex.I ∈ K)

omit [ProGalois] in
theorem columns_base :
    integralColumns (V hi).P.val integralBasis = entries PB.P.val := by
  funext e
  rw [integralColumns, integralBasis_cast, frame_comparison, Series.coeff_eq, entries, PB_entry]

theorem columns_orbit [NumberField K] (hs : KummerChoice σ)
    (n : ℕ) (τ : GK K) (he : galRes (σ ^ n) = τ) :
    integralColumns (transformed hi τ) integralBasis = orbit σ n := by
  funext e
  rw [integralColumns, integralBasis_cast, transformed_col hi hs n τ he, Series.coeff_eq]
  rfl

variable [CoverReady False]

include hi in
theorem preserves_powers [NumberField K] (d : LoopD.DQual)
    (hs : KummerChoice σ) (n : ℕ) (hn : galRes (σ ^ n) ∈ GK K) :
    PreservesOver K (entries PB.P.val) (orbit σ n) := by
  let τ : GK K := ⟨_, hn⟩
  have h : PreservesOver K (entries (V hi).P.val) (entries (transformed hi τ)) :=
    fun f hf => d (V hi) (ready hi) (continuous_gal hi) f hf Schanuel.Kummer.two emb τ
  have e := h.columns integralBasis
  rw [columns_base, columns_orbit hi hs n τ rfl] at e
  exact e

/-- Apply the upstream right-action theorem to the path frame. Powers that
fix the number field of each relation suffice for every complex parameter. -/
theorem preserves_orbit (d : LoopD.DQual) (hs : KummerChoice σ) (t : ℂ) :
    Preserves (entries PB.P.val) (orbit σ t) := by
  rw [orbit_linear]
  apply preserves_line
  intro L _ hL
  obtain ⟨m,hm,he⟩ := power_fixes L σ
  refine ⟨m, hm, fun n => ?_⟩
  rw [← orbit_linear]
  exact preserves_powers hL d hs _ (he n)

end
end Li2Project.Symmetric.Arithmetic
