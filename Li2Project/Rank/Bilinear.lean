module

public import Li2Project.Rank.Values
public import Li2Project.Rank.Ordinary

/-! Evaluation of the two low letters. The intermediate word has
length one, so the resulting functional is a sum of two bilinear terms. -/

@[expose] public noncomputable section

namespace Li2Project.Rank
open OAI.NumberTheory.Transcendence Curves MixedTate PathSpan
open Period

abbrev Bilinear := ℂ →ₗ[ℚ] ℂ →ₗ[ℚ] ℂ

variable {k J : Type} [Field k] (d : ObsData k J)

def box (x y : ℂ) : Table J := fun u => d.κ x u.1 * d.κ y u.2

def form (Φ : Table J →ₗ[ℂ] ℂ) : Bilinear :=
  LinearMap.mk₂ ℚ (fun x y => Φ (box d x y))
    (by
      intro x y z
      rw [← map_add]
      congr 1
      funext u
      simp [box, add_mul])
    (by
      intro c x y
      rw [← map_rat_smul]
      congr 1
      funext u
      simp only [box, map_smul, Finsupp.smul_apply, Pi.smul_apply]
      simp only [Rat.smul_def, mul_assoc])
    (by
      intro x y z
      rw [← map_add]
      congr 1
      funext u
      simp [box, mul_add])
    (by
      intro c x y
      rw [← map_rat_smul]
      congr 1
      funext u
      simp only [box, map_smul, Finsupp.smul_apply, Pi.smul_apply]
      simp only [Rat.smul_def]
      ring)

variable {s t : ℚ} (hs : s ∈ Set.Ioo (0 : ℚ) 1) (ht : t ∈ Set.Ioo (0 : ℚ) 1)
include hs ht

private theorem low_step (i j) :
    d.obs (fun _ => frame hs ht) (.low j) (single i) emptyW = d.κ (step s t i) j := by
  rw [d.obs_low, ite_eq_left (by rfl), TMatrix.unip_apply,
    frame_step, show (frame hs ht).deg (single i) = 1 from rfl, zpow_one,
    mul_div_cancel₀ _ tatePeriod_ne_zero]

private theorem low_edge (b i j) :
    d.obs (fun _ => frame hs ht) (.low j) (row b) (single i) = d.κ (edge s t b i) j := by
  rw [d.obs_low, ite_eq_left (by rfl), TMatrix.unip_apply,
    frame_edge, show (frame hs ht).deg (row b) = (↑(2 : ℕ) : ℤ) from rfl, zpow_natCast,
    ← mul_div_assoc, ← mul_assoc, ← pow_two, mul_div_cancel_left₀ _ (pow_ne_zero _ tatePeriod_ne_zero)]

theorem observed_interval (b) :
    observed d (frame hs ht) (row b) emptyW =
      box d (edge s t b false) (step s t false) +
      box d (edge s t b true) (step s t true) := by
  funext u
  rw [observed, Matrix.mul_apply,
    ← Finset.sum_subset (Finset.subset_univ {single false, single true}),
    Finset.sum_pair (by decide : single false ≠ single true), low_step, low_step,
    low_edge, low_edge]
  · rfl
  · intro w _ hw
    apply mul_eq_zero_of_right
    rw [d.obs_low, ite_eq_right]
    intro e
    have he : w.val.length = 1 := by
      change (w.val.length : ℤ) - 0 = 1 at e
      omega
    rcases w with ⟨_ | ⟨i, _ | ⟨j,l⟩⟩,hw'⟩
    · simp at he
    · apply hw
      cases i
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · simp at he

/-- Two constraints, from reading 00 and 01 respectively. -/
def Equations (B : Bilinear) (D : CDer) : Prop :=
  ∀ s t : ℚ, s ∈ Set.Ioo (0 : ℚ) 1 → t ∈ Set.Ioo (0 : ℚ) 1 → s ≠ t →
    B (lp t - lp s) (lp t - lp s) = 0 ∧
    B (-lp (1-s)) (lp t - lp s) + B (lp t) (lp (1-t) - lp (1-s)) =
      D (li2 (s : ℂ)) - D (li2 (t : ℂ))

omit hs ht in
theorem equations [FreeLine] [CharZero k] {D : CDer} (h : Fixes D)
    {Φ : Table J →ₗ[ℂ] ℂ} (law : PathLaw D d Φ) : Equations (form d Φ) D := by
  intro s t hs ht hne
  have eq (b : Bool) := interval_law hs ht hne law b
  simp only [observed_interval, map_add, velocity_row hs ht h] at eq
  constructor
  · have e := eq false
    have hz : box d 0 (step s t true) = 0 := by ext; simp [box]
    rw [show edge s t false true = 0 from rfl, hz, map_zero, add_zero] at e
    exact e
  · exact eq true

end Li2Project.Rank
