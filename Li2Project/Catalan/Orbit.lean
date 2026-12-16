module

public import Li2Project.Catalan.RationalAction

/-!
Two coordinates on the direct sum of the path comparison and the Tate
line. The order of the two letters in (5) determines the sign of the
translation. The final change of coordinates has algebraic coefficients.
-/

@[expose] public noncomputable section

namespace Li2Project.Symmetric.Arithmetic
open OAI.NumberTheory.Transcendence Curves
open Magnus Etale

def readT (v : TotalEntries → ℂ) : ℂ := v (.inr (), .inr ())

def readAB (v : TotalEntries → ℂ) : ℂ :=
  -(v (.inl mixedWord, .inl emptyWord) +
    (v (.inl mixedWord, .inl emptyWord) + v (.inl mixedWord, .inl firstWord)))

def readPair (v : TotalEntries → ℂ) : Option Unit → ℂ :=
  fun i => i.elim (readT v / (2 * Complex.I)) (fun _ => readAB v / (4 * Complex.I))

theorem preserves_readPair {v w : TotalEntries → ℂ} (h : Preserves v w) :
    Preserves (readPair v) (readPair w) := by
  let a : qbar := ⟨Complex.I, mem_algebraicClosure_iff.mpr (by
    apply IsIntegral.isAlgebraic
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact isIntegral_one.neg)⟩
  have ha : algebraMap qbar ℂ a = Complex.I := rfl
  let u : MvPolynomial TotalEntries qbar := MvPolynomial.X (.inl mixedWord, .inl emptyWord)
  let f : Option Unit → MvPolynomial TotalEntries qbar
    | none => MvPolynomial.X (.inr (), .inr ()) * MvPolynomial.C (2 * a)⁻¹
    | some _ =>
      -(u + (u + MvPolynomial.X (.inl mixedWord, .inl firstWord))) * MvPolynomial.C (4 * a)⁻¹
  have he (z : TotalEntries → ℂ) (i : Option Unit) :
      MvPolynomial.aeval z (f i) = readPair z i := by
    cases i <;> simp only [f, u, readPair, readT, readAB, div_eq_mul_inv, map_mul, map_neg,
      map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_inv₀, map_ofNat, ha] <;> rfl
  exact h.coordinates f (he v) (he w)

variable [FreeLine]

omit [FreeLine] in
theorem readAB_of_path (v : TotalEntries → ℂ) (F : M ℂ →ₗ[ℂ] M ℂ)
    (h : ∀ i j, v (.inl i, .inl j) = F (column ℂ j) i.val) :
    readAB v = -F (Δ ℂ) [false,true] := by
  simp only [readAB, h, column, mixedWord, emptyWord, firstWord, Δ, ell, map_add,
    Series.add_apply, Series.W_nil, Series.W_singleton]

theorem readAB_base : readAB (entries totalP) = 4 * Complex.I * catalan := by
  rw [readAB_of_path _ comparison (fun i j => PB_entry i j), comparison_delta]
  exact delta_AB

theorem comparison_skew : comparison (skew ℂ) [false,true] = tatePeriod ^ 2 := by
  rw [skew, X_mul_X, X_mul_X, map_sub, comparison_pair, comparison_pair, Series.sub_apply]
  have h := AB_secondCol false true
  have k := AB_secondCol true false
  simp only [ite_true, Bool.true_eq_false, Prod.mk.injEq, false_and, ite_false,
    neg_inj, neg_eq_zero] at h k
  rw [h,k,sub_zero]

omit [FreeLine] in
theorem readPair_eq {v : TotalEntries → ℂ} {z : ℂ} (ht : readT v = tatePeriod)
    (hab : readAB v = 4 * Complex.I * z) : readPair v = piPair z := by
  funext i
  cases i
  · change readT v / (2 * Complex.I) = piC
    rw [ht]
    change 2 * piC * Complex.I / (2 * Complex.I) = piC
    field_simp
  · change readAB v / (4 * Complex.I) = z
    rw [hab, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]

theorem readPair_base : readPair (entries totalP) = piPair (catalan : ℂ) :=
  readPair_eq (by simp [readT, entries, totalP]) readAB_base

variable [ProGalois] {σ : Gal(ℂ/ℚ)}

theorem readAB_power (hs : KummerChoice σ) (n : ℕ) :
    readAB (entries (totalP * totalG σ 1 ^ n)) =
      4 * Complex.I * catalan - n * emb (coefficient σ) * tatePeriod ^ 2 := by
  rw [totalG_pow, readAB_of_path _ (comparison.comp (complexAction σ n))
    (fun i j => total_path σ n i j), LinearMap.comp_apply, complex_delta hs,
    ← Nat.cast_smul_eq_nsmul ℂ n, map_add, map_smul, map_smul, comparison_delta,
    Series.add_apply, Series.smul_apply, Series.smul_apply, comparison_skew,
    smul_eq_mul, smul_eq_mul, ← delta_AB]
  ring

def step (σ : Gal(ℂ/ℚ)) : ℂ := emb (coefficient σ) * tatePeriod ^ 2 / (4 * Complex.I)

theorem step_ne (hs : KummerChoice σ) : step σ ≠ 0 :=
  div_ne_zero (mul_ne_zero (displacement_ne hs) (pow_ne_zero 2 tatePeriod_ne_zero))
    (mul_ne_zero (by norm_num) Complex.I_ne_zero)

def moved (σ : Gal(ℂ/ℚ)) (n : ℕ) : ℂ := catalan - n * step σ

theorem moved_injective (hs : KummerChoice σ) : Function.Injective (moved σ) := by
  intro m n h
  unfold moved at h
  exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ (step_ne hs) (sub_right_inj.mp h))

theorem readPair_power (hs : KummerChoice σ) (n : ℕ) :
    readPair (entries (totalP * totalG σ 1 ^ n)) = piPair (moved σ n) := by
  apply readPair_eq
  · rw [totalG_pow]
    exact total_tate σ n
  · rw [readAB_power hs, moved, step]
    field_simp

theorem preserves_pair [CurveTopo] [Curves.Perfect] [CoverReady False]
    (d : LoopD.DQual) (hs : KummerChoice σ) (n : ℕ) :
    Preserves (piPair (catalan : ℂ)) (piPair (moved σ n)) := by
  have h := preserves_readPair (preserves_via_rational d hs n)
  rw [← totalG_pow, readPair_base, readPair_power hs] at h
  exact h

end Li2Project.Symmetric.Arithmetic
