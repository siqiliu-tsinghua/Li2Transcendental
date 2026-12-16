module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
Upper unitriangular blocks. The coordinates x, y, w are in positions
(0,1), (1,2), (0,2), respectively. In the period matrices they act on
the right, with the Kummer block obtained by projection to x.
-/

@[expose] public noncomputable section

namespace Li2Project

@[ext] structure UT3 (R : Type) where
  x : R
  y : R
  w : R

namespace UT3
open Matrix

/-- Upper triangular blocks with leading entry 1, diagonal (1,a,b) and
off-diagonal entries in the same order as the three UT3 coordinates. -/
def upper3 {R : Type} [Semiring R] (a b x y w : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1,x,w; 0,a,y; 0,0,b]

@[simp] theorem upper3_apply {R : Type} [Semiring R] (a b x y w : R) (i j : Fin 3) :
    upper3 a b x y w i j = !![1,x,w; 0,a,y; 0,0,b] i j := rfl

theorem upper3_mul {R : Type} [Semiring R] (a b x y w c d u v z : R) :
    upper3 a b x y w * upper3 c d u v z =
      upper3 (a*c) (b*d) (u+x*c) (a*v+y*d) (z+x*v+w*d) := by
  simp only [upper3, Matrix.mul_fin_three, zero_mul, mul_zero, zero_add, add_zero, one_mul]

theorem map_upper3 {R S F : Type} [Semiring R] [Semiring S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (a b x y w : R) :
    (upper3 a b x y w).map f = upper3 (f a) (f b) (f x) (f y) (f w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact map_zero f | exact map_one f

section Ring
variable {R : Type} [CommRing R]

instance : One (UT3 R) := ⟨⟨0,0,0⟩⟩
instance : Mul (UT3 R) := ⟨fun a b => ⟨a.x+b.x,a.y+b.y,a.w+b.w+a.x*b.y⟩⟩
instance : Inv (UT3 R) := ⟨fun a => ⟨-a.x,-a.y,a.x*a.y-a.w⟩⟩

theorem one_def : (1 : UT3 R) = ⟨0,0,0⟩ := rfl
theorem mul_def (a b : UT3 R) : a*b = ⟨a.x+b.x,a.y+b.y,a.w+b.w+a.x*b.y⟩ := rfl
theorem inv_def (a : UT3 R) : a⁻¹ = ⟨-a.x,-a.y,a.x*a.y-a.w⟩ := rfl

instance : Group (UT3 R) where
  mul_assoc a b c := by simp only [mul_def]; ext <;> ring
  one_mul a := by simp [one_def,mul_def]
  mul_one a := by simp [one_def,mul_def]
  inv_mul_cancel a := by simp only [one_def,mul_def,inv_def]; ext <;> ring

def matrix (a : UT3 R) : Matrix (Fin 3) (Fin 3) R :=
  upper3 1 1 a.x a.y a.w

theorem matrix_injective : Function.Injective (matrix (R := R)) := by
  intro a b h
  exact UT3.ext (congrFun (congrFun h 0) 1) (congrFun (congrFun h 1) 2)
    (congrFun (congrFun h 0) 2)

@[simp] theorem matrix_one : matrix (1 : UT3 R) = 1 := Matrix.one_fin_three.symm

@[simp] theorem matrix_mul (a b : UT3 R) : matrix (a*b) = matrix a * matrix b := by
  simp only [matrix, mul_def, upper3_mul, one_mul, mul_one]
  congr 1 <;> ac_rfl

def toMatrix : UT3 R →* Matrix (Fin 3) (Fin 3) R where
  toFun := matrix
  map_one' := matrix_one
  map_mul' := matrix_mul

theorem matrix_pow (a : UT3 R) (n : ℕ) : matrix (a^n) = matrix a ^ n := map_pow toMatrix a n

def kummer (a : UT3 R) : Matrix (Fin 2) (Fin 2) R := !![1,a.x; 0,1]

@[simp] theorem kummer_one : kummer (1 : UT3 R) = 1 := Matrix.one_fin_two.symm

@[simp] theorem kummer_mul (a b : UT3 R) : kummer (a*b) = kummer a * kummer b := by
  simp only [kummer, mul_def, Matrix.mul_fin_two, mul_one, one_mul, mul_zero, zero_mul,
    zero_add, add_zero, add_comm b.x a.x]

def toKummer : UT3 R →* Matrix (Fin 2) (Fin 2) R where
  toFun := kummer
  map_one' := kummer_one
  map_mul' := kummer_mul

theorem commutator (a b : UT3 R) :
    a * b * a⁻¹ * b⁻¹ = ⟨0,0,a.x*b.y-b.x*a.y⟩ := by
  simp only [mul_def,inv_def]
  ext <;> ring

end Ring

theorem pow_coords (a : UT3 ℂ) (n : ℕ) :
    a ^ n = ⟨n*a.x,n*a.y,n*a.w + (n:ℂ)*(n-1)/2*a.x*a.y⟩ := by
  induction n with
  | zero => simp [one_def]
  | succ n ih =>
    rw [pow_succ,ih,mul_def,Nat.cast_succ]
    ext <;> ring

def weight (t : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  upper3 t (t^2) 0 0 0

def lowerWeight (a : UT3 ℂ) : UT3 ℂ := ⟨a.x/2,a.y/2,a.w/4⟩

theorem weight_inv : weight 2 * weight (1/2) = 1 := by
  rw [← matrix_one, one_def]
  norm_num [weight, matrix, upper3_mul]

theorem weight_conjugate (a : UT3 ℂ) :
    weight 2 * matrix a * weight (1/2) = matrix (lowerWeight a) := by
  simp only [weight, matrix, lowerWeight, upper3_mul, zero_mul, mul_zero, add_zero, zero_add]
  congr 1 <;> ring

def velocityWord (W : UT3 ℂ) := W * lowerWeight W⁻¹

theorem velocityWord_eq (a b w : ℂ) :
    velocityWord ⟨-b,a,w⟩ = ⟨-b/2,a/2,a*b/4+3*w/4⟩ := by
  simp only [velocityWord,lowerWeight,inv_def,mul_def]
  ext <;> ring

def isolate (V : UT3 ℂ) := lowerWeight V ^ 8 * (V⁻¹)^2

def shift (a b t : ℂ) : UT3 ℂ := ⟨-t*b,t*a,-t^2*a*b/2⟩

theorem isolate_eq (a b w : ℂ) :
    isolate (velocityWord ⟨-b,a,w⟩) = shift a b 1 := by
  rw [velocityWord_eq,isolate,pow_coords,pow_coords,mul_def]
  simp only [inv_def,lowerWeight,shift]
  ext <;> norm_num <;> ring

theorem shift_add (a b s t : ℂ) :
    shift a b (s+t) = shift a b s * shift a b t := by
  rw [mul_def]
  simp only [shift]
  ext <;> ring

theorem shift_pow (a b : ℂ) (n : ℕ) : shift a b 1 ^ n = shift a b n := by
  rw [pow_coords]
  simp only [shift]
  ext <;> ring

theorem shift_commutator (a b c d s t : ℂ) :
    shift a b s * shift c d t * (shift a b s)⁻¹ * (shift c d t)⁻¹ =
      ⟨0,0,s*t*(a*d-c*b)⟩ := by
  rw [commutator]
  simp only [shift]
  congr 1
  ring

end UT3
end Li2Project
