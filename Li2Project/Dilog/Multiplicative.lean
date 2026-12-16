module

public import Li2Project.Bridge.Projections
import Li2Project.Catalan.Symmetric

/-! Simultaneous independence of logarithms and dilogarithms at
multiplicatively independent algebraic numbers. -/

public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence Curves MixedTate MumfordTate

variable {ι : Type*} {z : ι → ℂ}

theorem independent_logOrDilog (hz : ∀ i, IsAlgebraic ℚ (z i))
    (hm : MultiplicativelyIndependent z) (kind : ι → Option Bool) :
    AlgebraicIndependent qbar
      (Sum.elim (piPair catalan) (fun i => logOrDilog (kind i) (z i))) := by
  have ha : ∀ i, z i ∈ qbar := fun i => mem_algebraicClosure_iff.mpr (hz i)
  have hl := (logList_independent_iff z).mpr hm
  exact independent_of_log_projection t4_symmetric log_projection ha
    (independent_logList ha hl) kind

theorem independent_dilogs (hz : ∀ i, IsAlgebraic ℚ (z i))
    (hm : MultiplicativelyIndependent z) (b : ι → Bool) :
    AlgebraicIndependent qbar
      (Sum.elim (piPair catalan) (fun i => if b i then upper (z i) else li2 (z i))) :=
  independent_logOrDilog hz hm (fun i => some (b i))

theorem pi_li2_of_infinite_order {x : ℂ} (ha : IsAlgebraic ℚ x)
    (hx : x ≠ 0) (ht : ¬IsOfFinOrder x) (b : Bool) :
    AlgebraicIndependent qbar (piPair (if b then upper x else li2 x)) := by
  have hi := independent_dilogs (fun _ : Unit => ha)
    (multiplicativelyIndependent_singleton hx ht) (fun _ => b)
  let f (i : Option Unit) : Option Unit ⊕ Unit := i.elim (.inl none) Sum.inr
  have hf : Function.Injective f := by
    rintro (_ | ⟨⟩) (_ | ⟨⟩) h <;> first | rfl | contradiction
  convert hi.comp f hf using 1
  funext i
  cases i <;> rfl

end Li2Project
