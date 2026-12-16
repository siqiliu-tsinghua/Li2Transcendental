module

import Li2Project.Rank.Law
import Li2Project.Rank.Ordinary
import Li2Project.Bridge.Curves

open Li2Project Li2Project.Rank
open OAI.NumberTheory.Transcendence Curves MixedTate PathSpan

attribute [local instance] Bridge.freeLine

#check @along_ab
#check @loop_ab
#check @frame_spec
#check @even_log

private theorem h₁ : (1/3 : ℚ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
private theorem h₂ : (2/3 : ℚ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num

example : IsPathMatrix poles ⟨_, inside h₂⟩ ⟨_, inside h₁⟩ 2 (frame h₂ h₁) :=
  interval_spec h₂ h₁

example : (frame h₁ h₂).logSV Period.ab emptyW = 0 :=
  frame_high h₁ h₂ true

example : (frame h₁ h₂).P.val Period.ab emptyW =
    li2 ((1/3 : ℚ) : ℂ) - li2 ((2/3 : ℚ) : ℂ) -
      (lp (2/3) - lp (1/3)) * lp (1 - 1/3) :=
  along_ab h₁ h₂

example (D : CDer) :
    ∃ (J : Type) (d : ObsData K J) (Φ : Table J →ₗ[ℂ] ℂ),
      ∀ (s t : ℚ) (hs : s ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioo 0 1), s ≠ t →
        ∀ b, Φ (observed d (frame hs ht) (row b) emptyW) =
          (frame hs ht).toSys.velocityR D (row b) emptyW := by
  obtain ⟨J, d, Φ, h⟩ := rational_path_law D
  exact ⟨J, d, Φ, fun _ _ hs ht hne => interval_law hs ht hne h⟩

#print axioms Li2Project.Rank.along_ab
#print axioms Li2Project.Rank.frame_spec
#print axioms Li2Project.Rank.frame_high
#print axioms Li2Project.Rank.interval_law
