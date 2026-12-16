module

public import Li2Project.Catalan.Shuffle
public import Li2Project.Catalan.Mobius

/-!
The degree-two part of the actual Galois action on loops.
For χ = 1 its two unknown coefficients multiply the same commutator.
Changing the base point changes the coefficients by the two Kummer
displacements of the connecting path.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Etale
open OAI.NumberTheory.Transcendence Curves
open Paths Magnus
open Series (X W)

variable {a b : Paths.X} {σ : Gal(ℂ/ℚ)}

abbrev Module₂ := M ℤ_[2]

theorem skew_01 (t : ℤ_[2]) : (t • skew ℤ_[2]) [false,true] = t := by
  simp [skew, X_mul_X]

theorem mul_pure {u v : Module₂} (hu : u [] = 1) (hv : v ∈ J ℤ_[2] ^ 2) :
    u * v = v := by
  have h := mul_J_sq (u := u - 1) (mem_J.mpr (by simp [hu])) hv
  rwa [sub_mul, one_mul, sub_eq_zero] at h

theorem pure_mul {u v : Module₂} (hu : u ∈ J ℤ_[2] ^ 2) (hv : v [] = 1) :
    u * v = u := by
  have h := J_sq_mul (v := v - 1) hu (mem_J.mpr (by simp [hv]))
  rwa [mul_sub, mul_one, sub_eq_zero] at h

theorem comm_mem (u : Module₂) (i : Bool) : u * X i - X i * u ∈ J ℤ_[2] ^ 2 := by
  rw [mem_J_sq]
  simp [mul_single, mul_comm]

variable [FreeLine] [ProGalois]

def correction (σ : Gal(ℂ/ℚ)) (a : Paths.X) (i : Bool) : ℤ_[2] :=
  (push σ a a (X i) - X i : Module₂) [false,true]

theorem push_X (hs : KummerChoice σ) (ha : σ (a : ℂ) = a) (i : Bool) :
    push σ a a (X i) = X i + correction σ a i • skew ℤ_[2] := by
  obtain ⟨q, hq⟩ := exists_rel ha ha (.of (positiveBasis.gen a i))
  have he := words_diff (hq.loop_single hs)
  rw [← push_eval hq] at he
  simp only [words, PathBasis.proBetti_of, PathBasis.betti_gen, map_add, push_one,
    add_sub_add_left_eq_sub, Series.add_apply] at he
  rw [add_comm, ← sub_eq_iff_eq_add]
  simpa only [correction, Series.sub_apply, add_sub_add_left_eq_sub] using he

theorem push_pair (hs : KummerChoice σ) (ha : σ (a : ℂ) = a) (i j : Bool) :
    push σ a a (W [i,j]) = W [i,j] := by
  rw [← X_mul_X, push_mul σ a a a, push_X hs ha, push_X hs ha]
  have h (k : Bool) : (X k : Module₂) ∈ J ℤ_[2] := mem_J.mpr (by simp)
  have h' : (X j : Module₂) + correction σ a j • skew ℤ_[2] ∈ J ℤ_[2] :=
    mem_J.mpr (by simp [skew, X_mul_X])
  rw [add_mul, J_sq_mul (skew_mem _) h', add_zero, mul_add,
    mul_J_sq (h _) (skew_mem _), add_zero]

theorem push_pure (hs : KummerChoice σ) (ha : σ (a : ℂ) = a)
    {v : Module₂} (hv : v ∈ J ℤ_[2] ^ 2) : push σ a a v = v := by
  have h := mem_J_sq.mp hv
  have he := (seven (R := ℤ_[2])).left_inv v
  change assemble (v []) (fun i => v [i]) (fun i j => v [i,j]) = v at he
  rw [← he]
  simp [assemble, h.1, h.2, quadratic, X_mul_X, push_pair hs ha]

theorem push_loop (hs : KummerChoice σ) (ha : σ (a : ℂ) = a) (v : Module₂) :
    push σ a a v = v + (v [false] * correction σ a false +
      v [true] * correction σ a true) • skew ℤ_[2] := by
  let w : Module₂ := v [] • (1 : Module₂) + v [false] • X false + v [true] • X true
  have hv : v - w ∈ J ℤ_[2] ^ 2 := by
    rw [mem_J_sq]
    constructor
    · simp [w]
    · intro i; cases i <;> simp [w]
  have e := push_pure hs ha hv
  rw [map_sub] at e
  rw [← sub_add_cancel (push σ a a v) (push σ a a w), e]
  simp only [w, map_add, map_smul, push_one, push_X hs ha, smul_add, smul_smul, add_smul]
  abel

theorem Rel.push_pure {p q : ProPath a b} (h : Rel σ p q)
    (hs : KummerChoice σ) (ha : σ (a : ℂ) = a)
    {v : Module₂} (hv : v ∈ J ℤ_[2] ^ 2) : push σ a b v = v := by
  calc
    _ = push σ a b (words p * v) := by rw [mul_pure (words_nil _) hv]
    _ = words q * v := by rw [push_mul σ a a b, push_eval h, Etale.push_pure hs ha hv]
    _ = v := mul_pure (words_nil _) hv

theorem Rel.change_base {p q : ProPath a b} (h : Rel σ p q)
    (hs : KummerChoice σ) (ha : σ (a : ℂ) = a) (hb : σ (b : ℂ) = b) (i : Bool) :
    correction σ b i = correction σ a i +
      ((words q [false] - words p [false]) * (X i : Module₂) [true] -
       (X i : Module₂) [false] * (words q [true] - words p [true])) := by
  have e := h.push_pure hs ha (comm_mem (words p) i)
  rw [map_sub, push_mul σ a a b, push_mul σ a b b, push_eval h, push_X hs ha, push_X hs hb,
    mul_add, add_mul, mul_pure (words_nil q) (skew_mem _),
    pure_mul (skew_mem _) (words_nil q)] at e
  have h01 := congrArg (fun u : Module₂ => u [false,true]) e
  simp only [Series.sub_apply, Series.add_apply, skew_01, mul_pair, words_nil,
    Series.X_apply_nil] at h01
  linear_combination -h01

theorem Rel.change_zero {p q : ProPath a b} (h : Rel σ p q)
    (hs : KummerChoice σ) (ha : σ (a : ℂ) = a) (hb : σ (b : ℂ) = b) :
    correction σ b false =
      correction σ a false - (words q [true] - words p [true]) := by
  simpa [sub_eq_add_neg] using h.change_base hs ha hb false

theorem Rel.change_one {p q : ProPath a b} (h : Rel σ p q)
    (hs : KummerChoice σ) (ha : σ (a : ℂ) = a) (hb : σ (b : ℂ) = b) :
    correction σ b true =
      correction σ a true + (words q [false] - words p [false]) := by
  simpa using h.change_base hs ha hb true

end Li2Project.Symmetric.Etale
