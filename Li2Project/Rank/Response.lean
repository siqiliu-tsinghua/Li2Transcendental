module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Ink

/-! The weight-two part of a natural operator on a saturated system
factors through two low letters whenever the high letters vanish.
The same linear functional works across different objects. -/

@[expose] public noncomputable section

namespace Li2Project.Rank
open CategoryTheory Limits Triangulated NumberField
open OAI.NumberTheory.Transcendence MixedTate MT Sheet PathSpan

abbrev Table (J : Type) := J × J → ℂ

private theorem graph_functional {U : Type} [AddCommGroup U] [Module ℂ U]
    (G : Submodule ℂ (U × ℂ)) (h : ∀ z ∈ G, z.1 = 0 → z.2 = 0) :
    ∃ L : U →ₗ[ℂ] ℂ, ∀ z ∈ G, L z.1 = z.2 := by
  let f := (LinearMap.fst ℂ U ℂ).comp G.subtype
  let g := (LinearMap.snd ℂ U ℂ).comp G.subtype
  have hi : Function.Injective f := by
    intro x y he
    change x.val.1 = y.val.1 at he
    exact Subtype.ext (Prod.ext he
      (sub_eq_zero.mp (h _ (G.sub_mem x.property y.property) (sub_eq_zero.mpr he))))
  let e := LinearEquiv.ofInjective f hi
  obtain ⟨L,hL⟩ := (g.comp e.symm.toLinearMap).exists_extend
  refine ⟨L, fun z hz => ?_⟩
  let y : G := ⟨z,hz⟩
  have he := LinearMap.congr_fun hL (e y)
  change L (f y) = g (e.symm (e y)) at he
  rw [e.symm_apply_apply] at he
  exact he

variable {C : Type*} [Category* C] {S : Sheet C}
    {F J : Type} [Field F] {X Y : S.Obj}

/-- No tensor compatibility is required here. -/
structure Operator (S : Sheet C) where
  run (X : S.Obj) : Module.End ℂ X.V
  natural {X Y : S.Obj} (f : X.hom Y) (x : X.V) :
    run Y (act f x) = act f (run X x)

variable (o : Ink S F J) (A : Operator S)

def entries (x : X.V) (L : X.V →ₗ[ℂ] ℂ) : Table J :=
  fun u => L (o.play [.low u.1, .low u.2] x)

def highZero (x : X.V) (L : X.V →ₗ[ℂ] ℂ) : Prop :=
  ∀ r : InfinitePlace F, L (o.play [.high r 0] x) = 0

private theorem words_zero {x : X.V} {L : X.V →ₗ[ℂ] ℂ}
    (h : highZero o x L) (e : entries o x L = 0) (w : List (Letter F J))
    (hw : 0 + weight w = 2) : L (o.play w x) = 0 := by
  have ht := length_le_weight w
  match w with
  | [] => simp at hw
  | [.low _] => simp at hw
  | [.high r n] =>
    simp only [weight_cons, weight_nil, Letter.wt_high] at hw
    have : n = 0 := by omega
    subst n
    exact h r
  | [.low i,.low j] => exact congrFun e (i,j)
  | [.low _,.high _ _] =>
    simp only [weight_cons, Letter.wt_low, Letter.wt_high, weight_nil] at hw
    omega
  | [.high _ _,l] =>
    have := Letter.wt_pos l
    simp only [weight_cons, Letter.wt_high, weight_nil] at hw
    omega
  | _::_::_::_ => simp only [List.length_cons] at ht; omega

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [S.Good]

private def responseGraph : Submodule ℂ (Table J × ℂ) where
  carrier := {z | ∃ (X : S.Obj) (x : X.V) (L : X.V →ₗ[ℂ] ℂ),
    Point X.d 0 x ∧ highZero o x L ∧ entries o x L = z.1 ∧
    L (part X.d 2 (A.run X x)) = z.2}
  zero_mem' := by
    refine ⟨S.line 0, S.oneV 0, 0, S.point_oneV 0, ?_, ?_, rfl⟩
    · exact fun _ => rfl
    · rfl
  add_mem' := by
    rintro a b ⟨X,x,L,hx,hr,he,hv⟩ ⟨Y,y,M,hy,hs,hf,hw⟩
    obtain ⟨Z,⟨e⟩⟩ := exists_pairIso X Y
    refine ⟨Z,e.pack x y,L.comp (act e.p) + M.comp (act e.q),e.point hx hy,?_,?_,?_⟩
    · intro r
      simp only [LinearMap.add_apply, LinearMap.comp_apply, ← o.play_act,
        e.p_pack, e.q_pack, hr r, hs r, add_zero]
    · funext u
      simp only [entries, LinearMap.add_apply, LinearMap.comp_apply, ← o.play_act,
        e.p_pack, e.q_pack]
      exact congrArg₂ (· + ·) (congrFun he u) (congrFun hf u)
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, ← part_act, ← A.natural,
        e.p_pack, e.q_pack, hv, hw, Prod.snd_add]
  smul_mem' := by
    rintro a b ⟨X,x,L,hx,hr,he,hv⟩
    refine ⟨X,x,a • L,hx,?_,?_,?_⟩
    · intro r
      rw [LinearMap.smul_apply, hr r, smul_zero]
    · exact congrArg (a • ·) he
    · rw [LinearMap.smul_apply, hv]; rfl

variable [IsTriangulated C] [Linear ℚ C] [NumberField F]

theorem response_of_saturation (sat : o.Saturated) :
    ∃ Φ : Table J →ₗ[ℂ] ℂ, ∀ (X : S.Obj) (x : X.V) (L : X.V →ₗ[ℂ] ℂ),
      Point X.d 0 x → highZero o x L →
      Φ (entries o x L) = L (part X.d 2 (A.run X x)) := by
  have hk : ∀ z ∈ responseGraph o A, z.1 = 0 → z.2 = 0 := by
    rintro z ⟨X,x,L,hx,hr,he,hv⟩ hz
    obtain ⟨Y,i,y,hi,rfl,cy⟩ := exists_cyclic x
    rw [← hv, A.natural, part_act]
    refine sat.sound 0 2 (point_of_mono hi hx) cy (L.comp (act i)) ?_ _ (at_part _ _ _)
    intro w hw
    rw [LinearMap.comp_apply, ← o.play_act]
    exact words_zero o hr (he.trans hz) w hw
  obtain ⟨Φ,hΦ⟩ := graph_functional _ hk
  exact ⟨Φ, fun X x L hx hr => hΦ (_,_) ⟨X,x,L,hx,hr,rfl,rfl⟩⟩

end Li2Project.Rank
