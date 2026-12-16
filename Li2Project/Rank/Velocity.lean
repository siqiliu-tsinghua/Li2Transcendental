module

public import Li2Project.Rank.Response
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Symphony
public import OAI.NumberTheory.Transcendence.Groups.Velocity.Defs

/-! Arbitrary field derivations act naturally in rational mixed Tate frames. -/

@[expose] public noncomputable section

namespace Li2Project.Rank
open CategoryTheory NumberField Matrix
open OAI.NumberTheory.Transcendence MixedTate Groups MT Sheet PathSpan

variable {m n k J : Type} [Field k] (D : CDer)

private theorem kill_matrix {f : Matrix m n ℂ} (r : IsRationalPoint ℚ f) (i j) :
    D (f i j) = 0 := by
  obtain ⟨q, e⟩ := isRationalPoint_iff.mp (isRationalPoint_matrix_iff.mp r i j)
  rw [← e, D.map_algebraMap]

private theorem intertwine_velocity [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    {P : TMatrix n} {Q : TMatrix m} {f : Matrix m n ℂ}
    (h : P.toSys.IsHom Q.toSys f) :
    Q.toSys.velocityR D * P.dR Q f = P.dR Q f * P.toSys.velocityR D := by
  have e : Q.toSys.P.val * f = P.dR Q f * P.toSys.P.val :=
    (P.dR_eq_iff Q f _).mp rfl
  have hL : (Q.toSys.P.val * f).map D = Q.toSys.P.val.map D * f := by
    ext i j
    simp only [map_apply, mul_apply, map_sum, D.leibniz, kill_matrix D h.rat,
      smul_eq_mul, zero_mul, add_zero, mul_comm]
  have hR : (P.dR Q f * P.toSys.P.val).map D = P.dR Q f * P.toSys.P.val.map D := by
    ext i j
    simp only [map_apply, mul_apply, map_sum, D.leibniz,
      kill_matrix D (TMatrix.rat_dR_of_isHom h), smul_eq_mul, mul_zero, add_zero]
  have a : Q.toSys.velocityR D * P.dR Q f * P.toSys.P.val =
      P.dR Q f * P.toSys.velocityR D * P.toSys.P.val := by
    rw [Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, RSys.velocityR_mul_P, ← hL, e,
      hR, Matrix.mul_assoc, RSys.velocityR_mul_P]
  apply_fun (· * (P.toSys.P⁻¹).val) at a
  simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using a

def velocity (A : Score k) : Operator A.sheet where
  run X := ((X.tm A.s).toSys.velocityR D).mulVecLin
  natural {X Y} f x := by
    simp only [mulVecLin_apply, act_eq, mulVec_mulVec]
    rw [Score.mat_eq, intertwine_velocity D (P := X.tm A.s) (Q := Y.tm A.s)
      ((Score.sign f).ok.mor A.s)]

def twoLow (d : ObsData k J) (G : Glyph k) (i j : G.n) : Table J :=
  fun t => (G.obs d (.low t.1) * G.obs d (.low t.2)) i j

theorem velocity_response [NumberField k] (A : Score k) [A.Clear]
    {d : ObsData k J} (d' : Sharp d) (sat : (A.ink d').Saturated) :
    ∃ Φ : Table J →ₗ[ℂ] ℂ, ∀ (G : Glyph k), A.Contains G →
      ∀ (i j : G.n), G.deg i = 2 → G.deg j = 0 →
        (∀ v, G.obs d (.high v 0) i j = 0) →
        Φ (twoLow d G i j) = (G.tm A.s).toSys.velocityR D i j := by
  obtain ⟨Φ, hΦ⟩ := response_of_saturation _ (velocity D A) sat
  refine ⟨Φ, ?_⟩
  intro G c i j hi hj h
  obtain ⟨M, m, ⟨v⟩⟩ := c
  let X : A.sheet.Obj := ⟨M, m, G, v⟩
  have g := point_basis G.deg j
  rw [hj] at g
  have hh : highZero (A.ink d') (X := X) (basisVec j) (LinearMap.proj i) := by
    intro r
    rw [Ink.play_eq, basisVec, mulVec_single_one, LinearMap.proj_apply]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact h r
  have et : entries (A.ink d') (X := X) (basisVec j) (LinearMap.proj i) =
      twoLow d G i j := by
    funext u
    rw [entries, Ink.play_eq, basisVec, mulVec_single_one, LinearMap.proj_apply]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rfl
  rw [← et, hΦ X _ _ g hh, LinearMap.proj_apply, part_apply,
    ite_eq_left (show X.d i = 2 from hi)]
  change ((G.tm A.s).toSys.velocityR D *ᵥ basisVec j) i = _
  rw [basisVec, mulVec_single_one]
  rfl

end Li2Project.Rank
