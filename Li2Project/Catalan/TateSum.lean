module

public import Li2Project.Catalan.PeriodTransfer

/-!
Adjoin the Tate line to the seven-dimensional comparison. Its period is
already a fixed entry of the path matrix, so the enlarged system inherits
the same right stability via a polynomial substitution.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Arithmetic
open OAI.NumberTheory.Transcendence Curves Matrix
open Magnus Etale

abbrev Total := Index ⊕ Unit
abbrev TotalEntries := Total × Total

def emptyWord : Index := ⟨[], by decide⟩
def firstWord : Index := ⟨[false], by decide⟩
def mixedWord : Index := ⟨[false,true], by decide⟩

theorem pure_skew : skew ℂ ∈ J ℂ ^ 2 := by simpa using skew_mem (1 : ℂ)

variable [FreeLine]

theorem PB_tate : PB.P.val firstWord firstWord = tatePeriod := by
  rw [PB_entry]
  change comparison (Series.X false) [false] = _
  rw [comparison_X, firstCol_single, ite_eq_left rfl]

def totalP : Matrix Total Total ℂ :=
  fromBlocks PB.P.val 0 0 (tatePeriod • (1 : Matrix Unit Unit ℂ))

variable [ProGalois] {σ : Gal(ℂ/ℚ)}

def totalG (σ : Gal(ℂ/ℚ)) (t : ℂ) : Matrix Total Total ℂ :=
  fromBlocks (Series.toMatrix (complexAction σ t)) 0 0 1

theorem totalG_zero (σ : Gal(ℂ/ℚ)) : totalG σ 0 = 1 := by
  have h : complexAction σ 0 = LinearMap.id := by
    ext v : 1
    simp [complexAction]
  rw [totalG, h, Series.toMatrix_id, fromBlocks_one]

theorem totalG_add (σ : Gal(ℂ/ℚ)) (t u : ℂ) :
    totalG σ (t + u) = totalG σ t * totalG σ u := by
  have h : complexAction σ (t + u) = (complexAction σ t).comp (complexAction σ u) := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply, complexAction, complexAction, complexAction, shear_add,
      add_mul, add_mul]
  simp [totalG, h, Series.toMatrix_comp, fromBlocks_multiply]

theorem totalG_pow (σ : Gal(ℂ/ℚ)) (n : ℕ) :
    totalG σ 1 ^ n = totalG σ (n : ℂ) := by
  induction n with
  | zero => simp [totalG_zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, totalG_add]

theorem orbit_tate (σ : Gal(ℂ/ℚ)) (t : ℂ) :
    orbit σ t (firstWord,firstWord) = tatePeriod := by
  change comparison (complexAction σ t (Series.X false)) [false] = _
  rw [complexAction, shear_apply, map_add, map_smul, comparison_pure pure_skew,
    Series.add_apply, comparison_X, firstCol_single]
  simp [skew, X_mul_X]

theorem total_mul (σ : Gal(ℂ/ℚ)) (t : ℂ) :
    totalP * totalG σ t =
      fromBlocks (Series.toMatrix (comparison.comp (complexAction σ t))) 0 0
        (tatePeriod • (1 : Matrix Unit Unit ℂ)) := by
  have e : PB.P.val = Series.toMatrix comparison := rfl
  simp [totalP, totalG, e, fromBlocks_multiply, Series.toMatrix_comp]

theorem total_path (σ : Gal(ℂ/ℚ)) (t : ℂ) (i j : Index) :
    (totalP * totalG σ t) (.inl i) (.inl j) = orbit σ t (i,j) := by
  rw [total_mul]
  exact Series.toMatrix_apply _ _ _

theorem total_tate (σ : Gal(ℂ/ℚ)) (t : ℂ) :
    (totalP * totalG σ t) (.inr ()) (.inr ()) = tatePeriod := by
  rw [total_mul]
  simp

theorem preserves_total [CurveTopo] [Curves.Perfect] [CoverReady False]
    (d : LoopD.DQual) (hs : KummerChoice σ) (t : ℂ) :
    Preserves (entries totalP) (entries (totalP * totalG σ t)) := by
  let f : TotalEntries → MvPolynomial Entries qbar
    | (.inl i, .inl j) => MvPolynomial.X (i,j)
    | (.inr _, .inr _) => MvPolynomial.X (firstWord,firstWord)
    | _ => 0
  apply (preserves_orbit d hs t).coordinates f
  · rintro ⟨i|⟨⟩,j|⟨⟩⟩ <;> simp [f, entries, totalP, PB_tate]
  · rintro ⟨i|⟨⟩,j|⟨⟩⟩
    · rw [entries, total_path]
      exact MvPolynomial.aeval_X ..
    · simp [f, entries, total_mul]
    · simp [f, entries, total_mul]
    · rw [entries, total_tate]
      exact (MvPolynomial.aeval_X ..).trans (orbit_tate σ t)

end Li2Project.Symmetric.Arithmetic
