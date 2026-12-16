module

public import Li2Project.Orbit.PrimeFlow

/-! Composition on the whole relation locus, with the order of the four factors
chosen for right actions on the comparison matrix. -/

@[expose] public noncomputable section

namespace Li2Project.PrimeOrbit
open OAI.NumberTheory.Transcendence

@[simp] theorem move_zero (p : Nat.Primes) (v : Coord → ℂ) : move p 0 v = v := by
  funext i
  cases i <;> simp [move,formula]

theorem move_add (p : Nat.Primes) (s t : ℂ) (v : Coord → ℂ) :
    move p t (move p s v) = move p (s+t) v := by
  funext i
  cases i <;> simp only [move,formula] <;> ring

theorem move_inverse (p : Nat.Primes) (t : ℂ) :
    Function.LeftInverse (move p (-t)) (move p t) := by
  intro v
  rw [move_add,add_neg_cancel,move_zero]

theorem move_iterate (p : Nat.Primes) (v : Coord → ℂ) (n : ℕ) :
    (move p 1)^[n] v = move p n v := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,move_add,Nat.cast_succ]

def word (l : List (Nat.Primes × ℂ)) (v : Coord → ℂ) :=
  l.foldl (fun w z => move z.1 z.2 w) v

theorem word_stable (act : ∀ p, ∃ D, PrimeAction p D)
    (l : List (Nat.Primes × ℂ)) {v : Coord → ℂ} (hv : Preserves values v) :
    Preserves values (word l v) := by
  induction l generalizing v with
  | nil => exact hv
  | cons z l ih =>
    obtain ⟨D,hd⟩ := act z.1
    exact ih (move_stable hd hv z.2)

theorem word_preserves (act : ∀ p, ∃ D, PrimeAction p D)
    (l : List (Nat.Primes × ℂ)) : Preserves values (word l values) :=
  word_stable act l (.refl _)

def bracket (r p : Nat.Primes) (s t : ℂ) : List (Nat.Primes × ℂ) :=
  [(r,s),(p,t),(r,-s),(p,-t)]

def central (c : Point → ℂ) (v : Coord → ℂ) : Coord → ℂ
  | .L q => v (.L q) + c q
  | i => v i

theorem commutator_word (r p : Nat.Primes) (s t : ℂ) (v : Coord → ℂ) :
    word (bracket r p s t) v =
      central (fun q => s * t * (commCoeff r p q.val : ℂ)) v := by
  funext i
  cases i <;> simp only [word,bracket,List.foldl_cons,List.foldl_nil,move,formula,central,commCoeff] <;>
    push_cast <;> ring

def reciprocalPoint (s : OddPrime) : Point :=
  ⟨reciprocal s,(reciprocal_pos s).ne',(reciprocal_lt_one s).ne⟩

def familyCoord : Option Nat.Primes ⊕ OddPrime → Coord
  | .inl none => .pi
  | .inl (some r) => .prime r
  | .inr s => .L (reciprocalPoint s)

theorem family_values : values ∘ familyCoord = family := by
  funext i
  rcases i with (_|r)|s
  · rfl
  · rfl
  · simp [familyCoord,values,reciprocalPoint,reciprocal,family]

def translate (p : OddPrime) (t : ℂ) (i : Option Nat.Primes ⊕ OddPrime) : ℂ :=
  family i + if i = .inr p then t * diagValue p else 0

theorem diagonal_word (p : OddPrime) (t : ℂ) :
    word (bracket twoPrime p.val 1 t) values ∘ familyCoord = translate p t := by
  rw [commutator_word]
  funext i
  rw [Function.comp_apply,translate,← family_values,Function.comp_apply]
  rcases i with (_|r)|s
  · simp [familyCoord,central]
  · simp [familyCoord,central]
  · simp only [familyCoord,central,reciprocalPoint,commCoeff_reciprocal]
    by_cases h : p = s
    · subst s; simp
    · simp [h,Ne.symm h]

theorem translate_preserves (act : ∀ p, ∃ D, PrimeAction p D) (p : OddPrime) (t : ℂ) :
    Preserves family (translate p t) := by
  have h := (word_preserves act (bracket twoPrime p.val 1 t)).select familyCoord
  rwa [diagonal_word,family_values] at h

end Li2Project.PrimeOrbit
