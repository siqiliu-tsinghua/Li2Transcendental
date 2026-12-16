module

public import Li2Project.Catalan.EtalePaths
import OAI.NumberTheory.Transcendence.Shared.PadicMod

/-!
Integral two-adic winding numbers on the actual profinite paths.
The log lift is taken along the path and works across the negative real axis.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Etale
open OAI.NumberTheory.Transcendence Curves Schanuel.Kummer Complex
open Paths Magnus

variable {a b c : Paths.X} {σ : Gal(ℂ/ℚ)}

def logIntegral (p : πpath a b) (i : Bool) : ℂ :=
  iteratedIntegral p [poleForm poles i]

theorem exp_logIntegral (p : πpath a b) (i : Bool) :
    exp (logIntegral p i) = ((b : ℂ) - poles i) / ((a : ℂ) - poles i) :=
  exp_single_pole ..

def liftLog (p : Path a b) (i : Bool) (s : unitInterval) : ℂ :=
  logIntegral (.mk (p.subpath 0 s)) i

@[fun_prop] theorem continuous_liftLog (p : Path a b) (i : Bool) :
    Continuous (liftLog p i) :=
  continuous_iff_continuousAt.mpr fun s =>
    (single_deriv ..).branch_continuousAt p.continuous.continuousAt (branchAt_subpath p 0 s)

@[simp] theorem liftLog_zero (p : Path a b) (i : Bool) : liftLog p i 0 = 0 := by
  simp [liftLog, logIntegral]

@[simp] theorem liftLog_one (p : Path a b) (i : Bool) :
    liftLog p i 1 = logIntegral (.mk p) i := by simp [liftLog, logIntegral]

theorem exp_liftLog (p : Path a b) (i : Bool) (s : unitInterval) :
    exp (liftLog p i s) = ((p s : ℂ) - poles i) / ((p 0 : ℂ) - poles i) :=
  exp_logIntegral _ _

/-- The same logarithmic integral handles both z−1 and 1−z. The
constant factor cancels in the quotient along every subpath. -/
def MeasuresLetter (t : RingX) (i : Bool) : Prop :=
  IsUnit t ∧ ∀ z w : Paths.X, chart z t / chart w t =
    ((z : ℂ) - poles i) / ((w : ℂ) - poles i)

theorem unit_measures (i : Bool) : MeasuresLetter (unit i) i :=
  ⟨unit_isUnit i, fun z w => by rw [chart_unit, chart_unit]⟩

theorem MeasuresLetter.turns {t : RingX} {i : Bool} (ht : MeasuresLetter t i)
    (p : πpath a b) : Turns t (onPath (ProPath.of p)) (logIntegral p i) 0 := by
  induction p using Quotient.inductionOn with
  | _ p =>
  change Turns t (onPath (.of (.mk p))) (logIntegral (.mk p) i) 0
  rw [onPath, ProPath.map_of, ← Path.Homotopic.Quotient.mk_map]
  rw [← liftLog_one, ← sub_zero (liftLog p i 1), ← liftLog_zero p i]
  refine Turns.of_log ht.1 _ _ (continuous_liftLog p i) (fun s => ?_)
  rw [liftLog_zero, sub_zero, exp_liftLog, p.source]
  exact (ht.2 (p s) a).symm

theorem turns (p : πpath a b) (i : Bool) :
    Turns (unit i) (onPath (ProPath.of p)) (logIntegral p i) 0 :=
  (unit_measures i).turns p

variable [FreeLine]

@[simp] theorem words_nil (p : ProPath a b) : words p [] = 1 :=
  positiveBasis.aug_proBetti (R := ℤ_[2]) (n := 2) p

theorem words_trans (p : ProPath a b) (q : ProPath b c) :
    words (p.trans q) = words q * words p :=
  positiveBasis.proBetti_trans p q

theorem words_trans_single (p : ProPath a b) (q : ProPath b c) (i : Bool) :
    words (p.trans q) [i] = words p [i] + words q [i] := by
  rw [words_trans, mul_single, words_nil, words_nil, one_mul, mul_one]

theorem words_symm_single (p : ProPath a b) (i : Bool) :
    words p.symm [i] = -words p [i] := by
  rw [eq_neg_iff_add_eq_zero, ← words_trans_single]
  simp [words]

theorem MeasuresLetter.turns_loop {t : RingX} {i : Bool} (ht : MeasuresLetter t i)
    (p : ProPath a a) : Turns t (onPath p) 0 (words p [i]) := by
  refine ⟨ht.1, by erw [exp_zero, div_self (ht.1.map (chart a)).ne_zero], ?_⟩
  intro n B r hr w
  induction p using ProPath.induction with
  | of p =>
    simp only [words, PathBasis.proBetti_of,
      ← positiveBasis.map_betti (Int.castRingHom ℤ_[2]), Series.map_apply, Int.coe_castRingHom]
    have h := ht.turns p
    rw [logIntegral, integral_loop p i 2 (by decide)] at h
    exact (Turns.transfer (ℓ := 0) (by rw [zero_add]; exact h)).move n B r hr w
  | closed =>
    refine isClosed_eq ((((B.lc _ _ w).comp (fun v => v r)).continuous).comp
      (ProPath.continuous_map (chart : C(Paths.X, variety))))
      (continuous_const.mul (continuous_const.mul ?_))
    refine (continuous_of_discreteTopology (f := fun j => (tateChar (2^n) j : ℂ))).comp ?_
    exact (PadicInt.continuous_toZModPow n).comp
      ((Series.continuous_get [i]).comp positiveBasis.continuous_proBetti)

theorem turns_loop (p : ProPath a a) (i : Bool) :
    Turns (unit i) (onPath p) 0 (words p [i]) :=
  (unit_measures i).turns_loop p

theorem turns_relative (p : πpath a b) (q : ProPath a b) (i : Bool) :
    Turns (unit i) (onPath q) (logIntegral p i) (words q [i] - words (ProPath.of p) [i]) := by
  have h := (turns_loop (q.trans (ProPath.of p).symm) i).trans (turns p i)
  rw [zero_add, add_zero, words_trans_single, words_symm_single, ← sub_eq_add_neg] at h
  rw [onPath, onPath, ← ProPath.map_trans, ProPath.trans_assoc,
    ProPath.symm_trans, ProPath.trans_refl] at h
  exact h

theorem Rel.displacement {p : πpath a b} {q : ProPath a b} (h : Rel σ (ProPath.of p) q)
    (i : Bool) :
    words q [i] - words (ProPath.of p) [i] = shift σ (logIntegral p i) (logIntegral p i) := by
  simpa only [mul_zero, zero_add] using
    (turns p i).galois (turns_relative p q i) h

theorem Rel.loop_single {p q : ProPath a a} (h : Rel σ p q) (hs : KummerChoice σ)
    (i : Bool) : words q [i] = words p [i] := by
  simpa only [hs.cyclotomic, Units.val_one, one_mul, shift_zero, add_zero] using
    (turns_loop p i).galois (turns_loop q i) h

theorem Rel.gamma_single {d : Bool} {q : ProPath x y} (h : Rel σ (ProPath.of (gamma d)) q)
    (hs : KummerChoice σ) (i : Bool) : words q [i] = words (ProPath.of (gamma d)) [i] := by
  rw [← sub_eq_zero, h.displacement]
  cases i
  · exact hs.shift_A (by rw [exp_logIntegral, y_coe, x_coe, pole_zero, sub_zero, sub_zero])
  · apply hs.shift_B
    rw [exp_logIntegral, pole_one, y_coe, x_coe, ← neg_div_neg_eq, neg_sub, neg_sub,
      sub_neg_eq_add]

theorem Rel.gamma_mem {d : Bool} {q : ProPath x y} (h : Rel σ (ProPath.of (gamma d)) q)
    (hs : KummerChoice σ) :
    words (q.trans (ProPath.of (gamma d)).symm) - 1 ∈ J ℤ_[2] ^ 2 := by
  apply mem_J_sq.mpr
  constructor
  · rw [Series.sub_apply, words_nil]; simp
  · intro i
    rw [Series.sub_apply, words_trans_single, words_symm_single, h.gamma_single hs, add_neg_cancel]
    simp

end Li2Project.Symmetric.Etale
