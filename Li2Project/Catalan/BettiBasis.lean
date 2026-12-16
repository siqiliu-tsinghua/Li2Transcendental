module

public import Li2Project.Catalan.Columns
public import Li2Project.Catalan.MagnusParity
public import OAI.NumberTheory.Transcendence.Curves.Paths.ProBetti
public import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec

/-!
Integral coordinates adapted to γ₋ and the two *actual* positive loops.
The first loop need not be the generator supplied by FreeLine. Its linear
terms suffice for the change of basis in the truncated algebra.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric
open OAI.NumberTheory.Transcendence Curves
open Paths Magnus

variable [FreeLine]

theorem integral_loop {a : Paths.X} (p : πpath a a) (i : Bool) (n : ℕ) (hn : 1 ≤ n) :
    iteratedIntegral p [poleForm poles i] =
      tatePeriod * (positiveBasis.betti ℤ n p [i] : ℂ) := by
  let f : LoopChar a := .mk (fun q => iteratedIntegral q [poleForm poles i])
    (by intro q r; simp [single_trans])
  let g : LoopChar a := .mk (fun q => tatePeriod * (positiveBasis.betti ℤ n q [i] : ℂ))
    (by intro q r; simp [Series.mul_single_letter, mul_add])
  change f p = g p
  congr 1
  apply positiveBasis.char_ext
  intro j
  change iteratedIntegral _ _ = tatePeriod * (positiveBasis.betti ℤ n _ [i] : ℂ)
  rw [PositiveAround.single_pole poles i j _ (positiveBasis_gen a j), PathBasis.betti_gen]
  simp [Series.X_apply, eq_comm, mul_ite, hn]

variable (R : Type) [CommRing R]

theorem betti_positive {a : Paths.X} (p : πpath a a) (i j : Bool)
    (hp : PositiveAround (poles i) p) (n : ℕ) (hn : 1 ≤ n) :
    positiveBasis.betti R n p [j] = if j = i then 1 else 0 := by
  have he := integral_loop p j n hn
  rw [PositiveAround.single_pole poles j i p hp] at he
  have he' : (positiveBasis.betti ℤ n p [j] : ℂ) = if j = i then 1 else 0 := by
    apply mul_left_cancel₀ tatePeriod_ne_zero
    rw [← he]
    simp [mul_ite]
  have hz : positiveBasis.betti ℤ n p [j] = if j = i then 1 else 0 := by
    split <;> split at he' <;> first | contradiction | exact_mod_cast he'
  rw [← positiveBasis.map_betti (Int.castRingHom R), Series.map_apply, hz]
  simp

def bettiMarker (i : Bool) : M R := positiveBasis.betti R 2 (loop i) - 1

@[simp] theorem bettiMarker_nil (i : Bool) : bettiMarker R i [] = 0 := by
  simp [bettiMarker]

theorem bettiMarker_single (i j : Bool) :
    bettiMarker R i [j] = if j = i then 1 else 0 := by
  simp [bettiMarker, betti_positive R _ _ j (loop_positive i) 2 (by decide)]

theorem bettiMarker_mul (i j : Bool) :
    bettiMarker R i * bettiMarker R j = Series.W [i,j] := by
  apply Magnus.ext
  · simp
  · intro a; simp [mul_single]
  · intro a b
    simp only [mul_pair, bettiMarker_nil, bettiMarker_single, Series.W_apply]
    simp [mul_ite, ← ite_and, and_comm, eq_comm]

def loopChart : M R ≃ₐ[R] M R :=
  AlgEquiv.ofBijective (Series.subst (bettiMarker R) (by simp [Series.aug_apply]))
    (Series.bijective_subst_id_linear _ _ (fun _ j i => bettiMarker_single R i j))

@[simp] theorem loopChart_X (i : Bool) :
    loopChart R (Series.X i) = bettiMarker R i := Series.subst_X _ (by simp [Series.aug_apply]) i

@[simp] theorem loopChart_pair (i j : Bool) :
    loopChart R (Series.W [i,j]) = Series.W [i,j] := by
  rw [← X_mul_X, map_mul, loopChart_X, loopChart_X, bettiMarker_mul, X_mul_X]

theorem loopChart_sq {v : M R} (hv : v ∈ J R ^ 2) : loopChart R v = v := by
  have h := mem_J_sq.mp hv
  have he := (seven (R := R)).left_inv v
  change assemble (v []) (fun i => v [i]) (fun i j => v [i,j]) = v at he
  rw [← he]
  simp [assemble, h.1, h.2, quadratic, X_mul_X]

theorem loopChart_single (v : M R) (j : Bool) : loopChart R v [j] = v [j] := by
  change Series.subst (bettiMarker R) (by simp [Series.aug_apply]) v [j] = _
  rw [Series.subst_single]
  simp [bettiMarker_single]

theorem loopChart_nil (v : M R) : loopChart R v [] = v [] :=
  Series.aug_subst (bettiMarker R) (by simp [Series.aug_apply]) v

def bettiChart : M R ≃ₗ[R] M R :=
  (loopChart R).toLinearEquiv.trans
    (LinearEquiv.ofBijective (LinearMap.mulLeft R (positiveBasis.betti R 2 (gamma false)))
      (IsUnit.isUnit_iff_mulLeft_bijective.mp
      (positiveBasis.isUnit_betti (R := R) (n := 2) (gamma false))))

theorem bettiChart_apply (v : M R) :
    bettiChart R v = positiveBasis.betti R 2 (gamma false) * loopChart R v := rfl

@[simp] theorem bettiChart_one : bettiChart R 1 = positiveBasis.betti R 2 (gamma false) := by
  simp [bettiChart_apply]

theorem bettiChart_X (i : Bool) :
    bettiChart R (Series.X i) = positiveBasis.betti R 2 (gamma false) * bettiMarker R i := by
  simp [bettiChart_apply]

theorem bettiChart_sq {v : M R} (hv : v ∈ J R ^ 2) : bettiChart R v = v := by
  rw [bettiChart_apply, loopChart_sq R hv]
  have h := mul_J_sq (u := positiveBasis.betti R 2 (gamma false) - 1)
    (mem_J.mpr (by simp)) hv
  rwa [sub_mul, one_mul, sub_eq_zero] at h

@[simp] theorem bettiChart_pair (i j : Bool) :
    bettiChart R (Series.W [i,j]) = Series.W [i,j] :=
  bettiChart_sq R (mem_J_sq.mpr (by simp))

theorem bettiChart_delta : bettiChart R (Δ R) =
    positiveBasis.betti R 2 (gamma true) + positiveBasis.betti R 2 (gamma false) := by
  rw [← gamma_relation, PathBasis.betti_trans, Δ, ell, map_add, map_add, bettiChart_one,
    bettiChart_X, bettiMarker, mul_sub, mul_one]
  change _ = positiveBasis.betti R 2 (gamma false) *
    positiveBasis.betti R 2 (loop false) + _
  abel

variable {R} {S : Type} [CommRing S]

theorem map_loopChart (f : R →+* S) (v : M R) :
    Series.map f (loopChart R v) = loopChart S (Series.map f v) := by
  change Series.map f (Series.subst (bettiMarker R) (by simp [Series.aug_apply]) v) =
    Series.subst (bettiMarker S) (by simp [Series.aug_apply]) (Series.map f v)
  rw [Series.map_subst]
  simp [bettiMarker]
  rfl

theorem map_bettiChart (f : R →+* S) (v : M R) :
    Series.map f (bettiChart R v) = bettiChart S (Series.map f v) := by
  simp [bettiChart_apply, map_loopChart]

/-- The integral basis goes to the identical seven path combinations under
the ordinary-to-profinite comparison at every finite level and over ℤ₂. -/
theorem map_bettiChart_pro (S : Type) [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S] [CompactSpace S] [TotallyDisconnectedSpace S] (v : M ℤ) :
    Series.map (Int.castRingHom S) (bettiChart ℤ v) =
      positiveBasis.proBetti S 2 (.of (gamma false)) *
        Series.subst (fun i => positiveBasis.proBetti S 2 (.of (loop i)) - 1)
          (by simp) (Series.map (Int.castRingHom S) v) := by
  rw [map_bettiChart, bettiChart_apply]
  simp only [PathBasis.proBetti_of]
  rfl

end Li2Project.Symmetric
