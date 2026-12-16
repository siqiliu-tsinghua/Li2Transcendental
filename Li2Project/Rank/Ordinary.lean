module

public import Li2Project.Rank.Parity
public import Li2Project.Rank.PathScore

/-! The same rational interval supplies the same comparison for every
embedding of the ground field. -/

@[expose] public noncomputable section

namespace Li2Project.Rank
open OAI.NumberTheory.Transcendence Curves MixedTate PathSpan
open Period

variable (k : Type) [Field k] [CharZero k] {s t : ℚ}
    (hs : s ∈ Set.Ioo (0 : ℚ) 1) (ht : t ∈ Set.Ioo (0 : ℚ) 1) (hne : s ≠ t)

theorem interval_ne_pole (hs : s ∈ Set.Ioo (0 : ℚ) 1) (i) :
    (s : k) ≠ liPole 1 i := by
  cases i
  · rw [liPole_false]
    exact_mod_cast hs.1.ne'
  · rw [liPole_true, Units.val_one, inv_one]
    exact_mod_cast hs.2.ne

def intervalConfig : Config k where
  α := Bool
  p := liPole 1
  tgt := t
  src := s
  tgt_ne := interval_ne_pole k ht
  src_ne := interval_ne_pole k hs
  ne := by exact_mod_cast hne

variable {k}
include hs ht hne

theorem all_embeddings [FreeLine] (σ : k →+* ℂ) :
    let c := intervalConfig k hs ht hne
    IsPathMatrix (c.poles σ) (c.source σ) (c.target σ) 2 (frame hs ht) := by
  let c := intervalConfig k hs ht hne
  have e : c.poles σ = poles := by
    ext i
    change σ (liPole (1 : kˣ) i) = liPole 1 i
    cases i <;> simp
  have a : (c.source σ).val = (s : ℂ) := map_ratCast σ s
  have b : (c.target σ).val = (t : ℂ) := map_ratCast σ t
  have general : ∀ (p : Bool ↪ ℂ) (x y : poleDomain p), p = poles →
      x.val = (s : ℂ) → y.val = (t : ℂ) → IsPathMatrix p x y 2 (frame hs ht) := by
    rintro _ ⟨x,hx⟩ ⟨y,hy⟩ rfl rfl rfl
    exact interval_spec hs ht
  exact general _ _ _ e a b

theorem interval_law [FreeLine] {J : Type} {D : CDer} {d : ObsData k J}
    {Φ : Table J →ₗ[ℂ] ℂ} (law : PathLaw D d Φ) (b : Bool) :
    Φ (observed d (frame hs ht) (row b) emptyW) =
      (frame hs ht).toSys.velocityR D (row b) emptyW :=
  law (intervalConfig k hs ht hne) (frame hs ht) (all_embeddings hs ht hne)
    (row b) emptyW rfl rfl (frame_high hs ht b)

end Li2Project.Rank
