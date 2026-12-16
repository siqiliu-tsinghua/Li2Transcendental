module

public import Li2Project.Arithmetic.PrimeRank

/-! Prime-denominator fractions, with an explicit finite index at each height. -/

@[expose] public noncomputable section

namespace Li2Project

abbrev FractionsThrough (N : ℕ) :=
  (p : primesThrough N) × {a : Fin p.val.val // 0 < a.val}

namespace FractionsThrough
variable {N : ℕ}

def num (x : FractionsThrough N) : ℕ := x.2.val.val
def den (x : FractionsThrough N) : Nat.Primes := x.1.val
def arg (x : FractionsThrough N) : ℚ := (x.num : ℚ) / x.den.val

theorem pos (x : FractionsThrough N) : 0 < x.num := x.2.property
theorem lt (x : FractionsThrough N) : x.num < x.den.val := x.2.val.isLt
theorem le (x : FractionsThrough N) : x.den.val ≤ N := mem_primesThrough.mp x.1.property

theorem arg_pos (x : FractionsThrough N) : 0 < x.arg :=
  div_pos (by exact_mod_cast x.pos) (by exact_mod_cast x.den.property.pos)

theorem arg_lt_one (x : FractionsThrough N) : x.arg < 1 :=
  (div_lt_one (show 0 < (x.den.val : ℚ) by exact_mod_cast x.den.property.pos)).mpr
    (by exact_mod_cast x.lt)

theorem span (N : ℕ) :
    Submodule.span ℚ (Set.range (liSymbol ∘ (arg (N := N)))) = primeSymbolSpan N := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact liSymbol_mem_primeSymbolSpan x.den.property x.le x.pos x.lt
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,hN,a,ha,hl,rfl⟩
    let q : Nat.Primes := ⟨p,hp⟩
    let x : FractionsThrough N :=
      ⟨⟨q,mem_primesThrough.mpr hN⟩, ⟨a,hl⟩, ha⟩
    exact Submodule.subset_span (Set.mem_range_self x)

theorem rank (N : ℕ) :
    symbolRank (arg (N := N)) = (Nat.primeCounting N).choose 2 := by
  rw [symbolRank, span, finrank_primeSymbolSpan]

/-- Every oriented coordinate can be realized using fractions up to its larger prime. -/
theorem isolate {u : PrimePair} (hu : u.1.val < u.2.val) :
    ∃ c : FractionsThrough u.2.val →₀ ℚ,
      Finsupp.linearCombination ℚ (liSymbol ∘ arg) c = primeWedge u := by
  have hm : primeWedge u ∈ primeSymbolSpan u.2.val :=
    vWedge_mem_primeSymbolSpan le_rfl u.1.val u.1.property.pos hu
  rw [← span, ← Finsupp.range_linearCombination] at hm
  exact hm

end FractionsThrough

abbrev OrderedPrimes := {u : PrimePair // u.1.val < u.2.val}

/-- The choices depend only on rational valuations, not on transcendence results. -/
def primeCoefficients (u : OrderedPrimes) : FractionsThrough u.val.2.val →₀ ℚ :=
  (FractionsThrough.isolate (u := u.val) u.property).choose

theorem primeCoefficients_spec (u : OrderedPrimes) :
    Finsupp.linearCombination ℚ (liSymbol ∘ FractionsThrough.arg) (primeCoefficients u) =
      primeWedge u.val :=
  (FractionsThrough.isolate (u := u.val) u.property).choose_spec

end Li2Project
