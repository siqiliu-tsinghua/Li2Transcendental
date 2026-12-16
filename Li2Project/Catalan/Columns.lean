module

public import Li2Project.Catalan.PositiveLoop
public import Li2Project.Catalan.Magnus2

/-!
The seven columns in ordinary comparison. In particular the double
augmentation columns are literally τ² times the ordered word basis.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric
open OAI.NumberTheory.Transcendence Curves
open Paths Magnus

def hol {a b : Paths.X} (p : πpath a b) : M ℂ :=
  poleHolonomy poles (.fin 2) p

@[simp] theorem hol_nil {a b : Paths.X} (p : πpath a b) : hol p [] = 1 := by
  simp [hol, poleHolonomy]

@[simp] theorem hol_A {a b : Paths.X} (p : πpath a b) : hol p [false] = A p :=
  holonomy_apply _ _ (by simp)

@[simp] theorem hol_B {a b : Paths.X} (p : πpath a b) : hol p [true] = -B p := by
  rw [B, neg_neg]
  exact holonomy_apply _ _ (by simp)

@[simp] theorem hol_AB {a b : Paths.X} (p : πpath a b) : hol p [false,true] = -AB p := by
  rw [AB, neg_neg]
  exact holonomy_apply _ _ (by simp)

theorem hol_trans {a b c : Paths.X} (p : πpath a b) (q : πpath b c) :
    hol (p.trans q) = hol q * hol p := holonomy_trans ..

def delta : M ℂ := hol (gamma true) + hol (gamma false)

theorem delta_AB : -delta [false,true] = 4 * Complex.I * catalan := by
  rw [delta, Series.add_apply, hol_AB, hol_AB, ← neg_add, neg_neg, AB_delta]

theorem delta_A : delta [false] = 0 := by simp [delta, A_gamma]

theorem delta_B : delta [true] = -(tatePeriod / 2) := by
  simp only [delta, Series.add_apply, hol_B, B_gamma]
  ring

theorem delta_mem : delta ∈ ordinaryRat poles x y 2 :=
  Submodule.add_mem _ (poleHolonomy_mem poles 2 _) (poleHolonomy_mem poles 2 _)

variable [FreeLine]

def positiveBasis : PathBasis Paths.X Bool := (FreeLine.positive Paths.X poles rfl).choose

theorem positiveBasis_gen (a : Paths.X) (i : Bool) :
    PositiveAround (poles i) (positiveBasis.gen a i) :=
  (FreeLine.positive Paths.X poles rfl).choose_spec a i

def loop (i : Bool) : πpath x x := if i then positiveBasis.gen x true else loopZero

theorem loop_positive (i : Bool) : PositiveAround (poles i) (loop i) := by
  cases i
  · exact loopZero_positive
  · exact positiveBasis_gen x true

def marker (i : Bool) : M ℂ := hol (loop i) - 1

@[simp] theorem marker_nil (i : Bool) : marker i [] = 0 := by
  simp [marker]

theorem marker_mem (i : Bool) : marker i ∈ J ℂ := mem_J.mpr (marker_nil i)

theorem marker_single (i j : Bool) :
    marker i [j] = if j = i then tatePeriod else 0 := by
  rw [marker, Series.sub_apply, Series.one_apply, ite_eq_right (by simp), sub_zero]
  exact (holonomy_apply _ _ (by simp)).trans
    (PositiveAround.single_pole poles j i _ (loop_positive i))

def baseCol := hol (gamma false)
def firstCol (i : Bool) := baseCol * marker i
def secondCol (i j : Bool) := firstCol i * marker j

theorem delta_eq : delta = baseCol * (1 + hol (loop false)) := by
  have e : hol (gamma true) = hol (gamma false) * hol (loop false) :=
    (congrArg hol gamma_relation.symm).trans (hol_trans ..)
  rw [delta, e, baseCol, mul_add, mul_one, add_comm]

omit [FreeLine] in
@[simp] theorem baseCol_nil : baseCol [] = 1 := hol_nil _

@[simp] theorem firstCol_nil (i : Bool) : firstCol i [] = 0 := by
  simp [firstCol]

theorem firstCol_single (i j : Bool) :
    firstCol i [j] = if j = i then tatePeriod else 0 := by
  rw [firstCol, mul_single, marker_nil, baseCol_nil, mul_zero, add_zero, one_mul, marker_single]

theorem secondCol_eq (i j : Bool) :
    secondCol i j = tatePeriod ^ 2 • (Series.W [i,j] : M ℂ) := by
  apply Magnus.ext
  · simp [secondCol]
  · intro a; simp [secondCol, mul_single]
  · intro a b
    simp only [secondCol, mul_pair, firstCol_nil, marker_nil, firstCol_single, marker_single,
      Series.smul_apply, Series.W_apply]
    simp [ite_mul, mul_ite, and_comm, ← ite_and, eq_comm, sq]

/-- Convention test (5): pole 1 has residue −1 for b, so AB is minus word 01. -/
theorem AB_secondCol (i j : Bool) :
    -(secondCol i j [false,true]) = if (i,j) = (false,true) then -(tatePeriod ^ 2) else 0 := by
  cases i <;> cases j <;> simp [secondCol_eq]

theorem firstCol_mem (i : Bool) : firstCol i ∈ ordinaryRat poles x y 2 := by
  rw [firstCol, baseCol, marker, mul_sub, mul_one, ← hol_trans]
  exact Submodule.sub_mem _ (poleHolonomy_mem poles 2 _) (poleHolonomy_mem poles 2 _)

theorem secondCol_mem (i j : Bool) : secondCol i j ∈ ordinaryRat poles x y 2 := by
  rw [secondCol, firstCol, baseCol, marker, marker, mul_sub, mul_one, mul_sub, mul_one,
    sub_mul, ← hol_trans, ← hol_trans, ← hol_trans]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (poleHolonomy_mem poles 2 _) (poleHolonomy_mem poles 2 _))
    (Submodule.sub_mem _ (poleHolonomy_mem poles 2 _) (poleHolonomy_mem poles 2 _))

end Li2Project.Symmetric
