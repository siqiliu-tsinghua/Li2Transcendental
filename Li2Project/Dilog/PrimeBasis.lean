module

public import Li2Project.Arithmetic.AllSymbols
public import Li2Project.Dilog.Symbol
public import Li2Project.Orbit.PrimeAction
import Li2Project.Conditional.Symbol
import Li2Project.Orbit.Derivations

/-! A single independent family for all prime pairs and all bounds.
The last result uses rational linear combinations in place of single
dilogarithms, to get the identity matrix on the ordered commutators. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence
local notation "k" => algebraicClosure ℚ ℂ

def primeFamily : (Option Unit ⊕ Nat.Primes) ⊕ OrderedPrimes → ℂ :=
  Sum.elim pairLogs (fun u => li2 (primeArgument u))

theorem primeFamily_independent : AlgebraicIndependent k primeFamily :=
  independent_of_symbols primeArgument (fun _ => false) primeArgument_independent

/-- The same arguments work simultaneously for every N. -/
theorem bounded_primeFamily_independent (N : ℕ) :
    AlgebraicIndependent k (Sum.elim pairLogs fun u : pairsThrough N =>
      li2 (primeArgument (boundedPairs N u))) :=
  independent_of_symbols (primeArgument ∘ boundedPairs N) (fun _ => false)
    (primeArgument_independent.comp _ (boundedPairs N).injective)

/-- A finite statement with the actual numerator and denominator indices. -/
theorem independent_prime_denominators (N : ℕ) :
    ∃ f : Fin ((Nat.primeCounting N).choose 2) ↪ FractionsThrough N,
      AlgebraicIndependent k (Sum.elim pairLogs fun i => li2 (f i).arg) := by
  rw [← FractionsThrough.rank N]
  exact independent_symbol_subfamily (FractionsThrough.arg (N := N)) (fun _ => false)

def primeCombination (u : OrderedPrimes) : ℂ :=
  Finsupp.linearCombination ℚ (fun x => li2 (FractionsThrough.arg x)) (primeCoefficients u)

theorem PrimeAction.commutator_primeCombination {p r : Nat.Primes} {D E : CDer}
    (hd : PrimeAction r D) (he : PrimeAction p E) (u : OrderedPrimes) :
    ⁅D,E⁆ (primeCombination u) = (primeWedge u.val (r,p) : ℂ) := by
  have h := hd.symbol_combination he FractionsThrough.arg (fun _ => false) (primeCoefficients u)
  rw [primeCoefficients_spec] at h
  exact h

theorem PrimeAction.primeCombination_diagonal {v : OrderedPrimes} {D E : CDer}
    (hd : PrimeAction v.val.1 D) (he : PrimeAction v.val.2 E) (u : OrderedPrimes) :
    ⁅D,E⁆ (primeCombination u) = if u = v then 1 else 0 := by
  rw [hd.commutator_primeCombination he]
  change (primeWedge u.val v.val : ℂ) = _
  rw [primeWedge_eval u.property v.property]
  simp only [Subtype.val_inj]
  split <;> simp

theorem primeCombinations_independent :
    AlgebraicIndependent k (Sum.elim pairLogs primeCombination) := by
  have hi : LinearIndependent ℚ (fun u : OrderedPrimes => primeWedge u.val) :=
    primeWedge_independent (u := Subtype.val) Subtype.val_injective (fun u => u.property)
  apply independent_of_commutator_values pairLogs_independent hi
  rintro ⟨r,p⟩
  obtain ⟨D,hd⟩ := prime_velocity r
  obtain ⟨E,he⟩ := prime_velocity p
  exact ⟨⁅D,E⁆, hd.commutator_pairLogs he,
    hd.toAction.commutator_primeCombination he.toAction⟩

end Li2Project
