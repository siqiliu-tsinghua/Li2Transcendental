module

public import Li2Project.Orbit.Descent
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
Zariski closure of an arithmetic progression on an affine line.
The coefficient field may be ℚ or ℂ. We work in the prime spectrum,
using Euclidean connectedness only on the complex parameter line.
-/

@[expose] public noncomputable section

namespace Li2Project
open MvPolynomial

variable {ι : Type} (K : Type) [Field K] [Algebra K ℂ]

def zariskiPoint (x : ι → ℂ) : PrimeSpectrum (MvPolynomial ι K) :=
  pointToPoint x

theorem mem_zariskiPoint (x : ι → ℂ) (f : MvPolynomial ι K) :
    f ∈ (zariskiPoint K x).asIdeal ↔ aeval x f = 0 :=
  mem_vanishingIdeal_singleton_iff x f

theorem zariski_continuous_line (x v : ι → ℂ) :
    Continuous (fun t : ℂ => zariskiPoint K (fun i => x i + t * v i)) := by
  apply continuous_iff_isClosed.mpr
  intro s hs
  obtain ⟨I,rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus s).mp hs
  let U (f : MvPolynomial ι K) := {t : ℂ | aeval (fun i => x i + t * v i) f = 0}
  have h : ∀ f ∈ I, IsClosed (U f) := by
    intro f _
    obtain ⟨p,hp⟩ := line_polynomial x v f
    have he : U f = {t | p.eval t = 0} := by ext t; simp [U,hp]
    rw [he]
    exact isClosed_eq p.continuous continuous_const
  convert isClosed_biInter h using 1
  ext t
  simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.subset_def, SetLike.mem_coe,
    mem_zariskiPoint, Set.mem_iInter, U, Set.mem_ofPred_eq]

theorem line_in_closure {x v : ι → ℂ} {S : Set (ι → ℂ)}
    {m : ℕ} (hm : 0 < m) (h : ∀ n : ℕ, (fun i => x i + ((m*n : ℕ) : ℂ) * v i) ∈ S)
    (t : ℂ) :
    zariskiPoint K (fun i => x i + t * v i) ∈ closure (zariskiPoint K '' S) := by
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, PrimeSpectrum.mem_zeroLocus]
  intro f hf
  have hf' := (PrimeSpectrum.mem_vanishingIdeal (zariskiPoint K '' S) f).mp hf
  rw [SetLike.mem_coe, mem_zariskiPoint]
  obtain ⟨p,hp⟩ := line_polynomial x v f
  have hinj : Function.Injective (fun n : ℕ => ((m*n : ℕ) : ℂ)) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.cast_injective (R := ℂ) hab)
  have he : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨n,rfl⟩
    exact (hp _).trans ((mem_zariskiPoint K _ _).mp (hf' _ (Set.mem_image_of_mem _ (h n))))
  rw [← hp, he, Polynomial.eval_zero]

theorem line_in_component {x v : ι → ℂ} {S : Set (ι → ℂ)}
    {m : ℕ} (hm : 0 < m) (h : ∀ n : ℕ, (fun i => x i + ((m*n : ℕ) : ℂ) * v i) ∈ S)
    (t : ℂ) :
    zariskiPoint K (fun i => x i + t * v i) ∈
      connectedComponentIn (closure (zariskiPoint K '' S)) (zariskiPoint K x) := by
  apply (isPreconnected_range (zariski_continuous_line K x v)).subset_connectedComponentIn
    (x := zariskiPoint K x) (F := closure (zariskiPoint K '' S)) _ _ ⟨t,rfl⟩
  · exact ⟨0,by simp⟩
  · rintro _ ⟨u,rfl⟩
    exact line_in_closure K hm h u

end Li2Project
