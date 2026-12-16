module

public import Li2Project.Catalan.NumberFieldAction
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb

/-!
An algebraic (not topological) embedding sends the two-adic action to a
complex one-parameter subgroup. The original Betti basis change is integral,
so the same columns are used over ℤ₂, the number field, and ℂ.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Arithmetic
open OAI.NumberTheory.Transcendence Curves Matrix
open Magnus Etale

abbrev emb : ℤ_[2] →+* ℂ := Arith.Local.stdEmbInt 2

theorem emb_injective : Function.Injective emb := Arith.Local.stdEmbInt_injective 2

abbrev Entries := Index × Index

def column (R : Type) [CommRing R] (w : Index) : M R := Series.W w.val

@[simp] theorem map_column {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (w : Index) : Series.map f (column R w) = column S w :=
  Series.map_W _ _

theorem map_mv {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (L : M R →ₗ[R] M R) (v : M R) :
    (Series.toMatrix L).map f *ᵥ (Series.map f v).coeff = (Series.map f (L v)).coeff := by
  have e (u : M R) : (Series.map f u).coeff = f ∘ u.coeff := by funext i; simp
  rw [e, e, ← Series.toMatrix_mulVec]
  exact funext fun i => (f.map_mulVec _ _ i).symm

variable [FreeLine] [ProGalois] {σ : Gal(ℂ/ℚ)}

def complexAction (σ : Gal(ℂ/ℚ)) (t : ℂ) : M ℂ →ₗ[ℂ] M ℂ :=
  shear (t * emb (baseShift σ)) (t * emb (radialShift σ))

theorem action_map (hs : KummerChoice σ) (n : ℕ) (v : Module₂) :
    Series.map emb ((action σ)^[n] v) = complexAction σ n (Series.map emb v) := by
  rw [action_eq hs, shear_iterate, map_shear, map_mul, map_mul, map_natCast, complexAction]

theorem displacement_ne (hs : KummerChoice σ) : emb (coefficient σ) ≠ 0 :=
  fun h => coefficient_ne hs (emb_injective (h.trans (map_zero emb).symm))

theorem complex_delta (hs : KummerChoice σ) (n : ℕ) :
    complexAction σ n (Δ ℂ) =
      Δ ℂ + n • (emb (coefficient σ) • skew ℂ) := by
  have h := action_map hs n (Δ ℤ_[2])
  have e : Series.map emb (Δ ℤ_[2]) = Δ ℂ := by simp [Δ, ell]
  have hsk : Series.map emb (coefficient σ • skew ℤ_[2]) =
      emb (coefficient σ) • skew ℂ := by
    apply Magnus.ext
    · simp [skew, X_mul_X]
    · intro i; simp [skew, X_mul_X]
    · intro i j; simp [skew, X_mul_X]
  rw [action_iterate hs, map_add, map_nsmul, e, hsk] at h
  exact h.symm

variable [CurveTopo] [Curves.Perfect] {K : IntermediateField ℚ ℂ} (hi : Complex.I ∈ K)

def transformed (τ : GK K) : Matrix Index Index ℂ :=
  ((V hi).P * GeneralLinearGroup.map
    (emb.comp (ZHat.proj Schanuel.Kummer.two)) ((V hi).gal τ)).val

variable [NumberField K]

theorem transformed_eq (τ : GK K) (he : galRes σ = τ) :
    transformed hi τ = (V hi).P.val * (Series.toMatrix (push σ x y)).map emb := by
  rw [← frame_gal hi τ he]
  rfl

theorem transformed_col (hs : KummerChoice σ) (n : ℕ) (τ : GK K)
    (he : galRes (σ ^ n) = τ) (w : Index) :
    transformed hi τ *ᵥ (bettiChart ℂ (column ℂ w)).coeff =
      (comparison (complexAction σ n (column ℂ w))).coeff := by
  rw [transformed_eq hi τ he, ← Matrix.mulVec_mulVec,
    ← map_column emb w, ← map_bettiChart, map_mv, action_power hs,
    map_bettiChart, action_map hs, frame_comparison]

end Li2Project.Symmetric.Arithmetic
