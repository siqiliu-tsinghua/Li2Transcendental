module

public import Li2Project.Catalan.TorsionAnchor
public import OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois

/-!
Transport on the actual covers w^(2^n) = z and w^(2^n) = 1−z.
At (0,1) the two normalized units are both 1. The two corresponding
permutations determine the conjugating loop to the order needed for
degree-two inertia. In particular the second double cover detects parity.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Etale.KummerCover
open OAI.NumberTheory.Transcendence Curves Schanuel.Kummer Complex
open Paths

def coordinate (i : Bool) : RingX := if i then -unit true else unit false

theorem measures (i : Bool) : MeasuresLetter (coordinate i) i := by
  cases i
  · exact unit_measures false
  · refine ⟨(unit_isUnit true).neg, fun z w => ?_⟩
    simp only [coordinate, ite_true, map_neg, neg_div_neg_eq, chart_unit]

@[simp] theorem at_start (i : Bool) : chart x (coordinate i) = startUnit i := by
  cases i <;> simp only [coordinate, startUnit, Bool.false_eq_true, ite_false, ite_true,
    map_neg, chart_unit, pole_zero, pole_one, x_coe, sub_zero, neg_sub, sub_neg_eq_add]

def equation (i : Bool) (n : ℕ) : EtRoot RingX where
  n := 2^n
  ne := by positivity
  t := coordinate i
  t_unit := (measures i).1
  n_unit := by
    rw [← map_natCast (algebraMap ℚ RingX)]
    exact (isUnit_iff_ne_zero.mpr (by positivity)).map _

abbrev cover (i : Bool) (n : ℕ) : FinEt ℚ RingX :=
  FinEt.of ℚ RingX (equation i n).Alg

abbrev Fibre (z : ℂ) (n : ℕ) := {w : ℂ // w ^ (2^n : ℕ) = z}

def down {z : ℂ} {n : ℕ} (w : Fibre z (n+1)) : Fibre z n :=
  ⟨w.val ^ 2, by rw [← pow_mul, ← pow_succ']; exact w.property⟩

def identify (i : Bool) (n : ℕ) :
    (cover i n).Fiber (chart x) ≃ Fibre (startUnit i) n :=
  ((equation i n).equiv (chart x).toRingHom).trans
    (Equiv.subtypeEquivRight (fun w => by
      change w ^ (2^n : ℕ) = chart x (coordinate i) ↔ _
      rw [at_start]))

def transport (d : ProPath x x) (i : Bool) (n : ℕ) : Equiv.Perm (Fibre (startUnit i) n) :=
  (identify i n).permCongr ((cover i n).tr (onPath d))

theorem transport_apply [FreeLine] (d : ProPath x x) (i : Bool) (n : ℕ)
    (w : Fibre (startUnit i) n) :
    (transport d i n w).val =
      w.val * tateChar (2^n) (PadicInt.toZModPow n (words d [i])) := by
  let u := (identify i n).symm w
  have hw : u (equation i n).root = w.val :=
    congrArg Subtype.val ((identify i n).apply_symm_apply w)
  have h := ((measures i).turns_loop d).move n (cover i n) (equation i n).root
    (equation i n).root_pow u
  rw [hw, code, zero_div, exp_zero, one_mul] at h
  exact h

variable {σ : Gal(ℂ/ℚ)} {V : Words ℂ Bool}

def galois (σ : Gal(ℂ/ℚ)) {z : ℂ} (hz : σ z = z) (n : ℕ) : Equiv.Perm (Fibre z n) :=
  Equiv.subtypeEquiv σ.toEquiv (fun w => by
    change w ^ (2^n : ℕ) = z ↔ σ w ^ (2^n : ℕ) = z
    rw [← map_pow, ← σ.injective.eq_iff (a := w ^ (2^n : ℕ)) (b := z), hz])

theorem start_fixed (hs : KummerChoice σ) (i : Bool) : σ (startUnit i) = startUnit i := by
  cases i <;> simp [startUnit, hs.fixes_I]

def toTangent (hv : ToZero V) (i : Bool) (n : ℕ) : Fibre (startUnit i) n ≃ Fibre 1 n where
  toFun w := ⟨w.val * rootRatio V i n, hv.maps_fibre i n w.property⟩
  invFun w := ⟨w.val / rootRatio V i n, by
    rw [div_pow, w.property, rootRatio, exp_div_pow_two, hv.exp_unit, one_div, inv_inv]⟩
  left_inv w := Subtype.ext (mul_div_cancel_right₀ _ (exp_ne_zero _))
  right_inv w := Subtype.ext (div_mul_cancel₀ _ (exp_ne_zero _))

theorem toTangent_down (hv : ToZero V) (i : Bool) (n : ℕ)
    (w : Fibre (startUnit i) (n+1)) :
    down (toTangent hv i (n+1) w) = toTangent hv i n (down w) := by
  apply Subtype.ext
  change (w.val * rootRatio V i (n+1)) ^ 2 = w.val ^ 2 * rootRatio V i n
  rw [mul_pow, ToZero.ratio_compatible]

/-- First follow σ(p₀), then p₀⁻¹. -/
def displacement (hs : KummerChoice σ) (hv : ToZero V) (i : Bool) (n : ℕ) :
    Equiv.Perm (Fibre (startUnit i) n) :=
  (((galois σ (start_fixed hs i) n).symm.trans (toTangent hv i n)).trans
    (galois σ (map_one σ) n)).trans (toTangent hv i n).symm

variable [FreeLine] {d : ProPath x x}

/-- Equality of permutations in every finite root fibre of both towers. -/
theorem transport_eq (hs : KummerChoice σ) (hv : ToZero V)
    (hw : ∀ i, words d [i] = tangentShift σ V i) (i : Bool) (n : ℕ) :
    transport d i n = displacement hs hv i n := by
  ext w
  rw [transport_apply, hw]
  exact (hv.displacement hs i n w.val).symm

theorem transport_down (hs : KummerChoice σ) (hv : ToZero V)
    (hw : ∀ i, words d [i] = tangentShift σ V i) (i : Bool) (n : ℕ)
    (w : Fibre (startUnit i) (n+1)) :
    down (transport d i (n+1) w) = transport d i n (down w) := by
  rw [transport_eq hs hv hw, transport_eq hs hv hw]
  apply Subtype.ext
  change (σ (σ.symm w.val * rootRatio V i (n+1)) / rootRatio V i (n+1)) ^ 2 =
    σ (σ.symm (w.val ^ 2) * rootRatio V i n) / rootRatio V i n
  rw [div_pow, ← map_pow, mul_pow, ToZero.ratio_compatible, map_pow σ.symm]

theorem exchanges_sheets (hs : KummerChoice σ) (hv : ToZero V)
    (hw : ∀ i, words d [i] = tangentShift σ V i) (w : Fibre (startUnit true) 1) :
    (transport d true 1 w).val = -w.val := by
  rw [transport_eq hs hv hw]
  exact hv.swap hs (by simpa [startUnit] using w.property)

theorem odd_of_exchange (he : ∀ w : Fibre (startUnit true) 1,
    (transport d true 1 w).val = -w.val) :
    PadicInt.toZModPow 1 (words d [true]) = 1 := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (1 + I) (n := 2) (by decide)
  have hn : w ≠ 0 := fun h => one_add_I_ne (by rw [← hw,h]; norm_num)
  by_contra h
  have h0 : PadicInt.toZModPow 1 (words d [true]) = 0 :=
    (show ∀ a : ZMod (2^1), a ≠ 1 → a = 0 by decide) _ h
  have hh := he ⟨w,by simpa [startUnit] using hw⟩
  rw [transport_apply, h0] at hh
  apply hn
  apply neg_eq_self.mp
  simpa using hh.symm

end Li2Project.Symmetric.Etale.KummerCover
