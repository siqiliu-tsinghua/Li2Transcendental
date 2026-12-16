module

public import Mathlib.Data.Nat.Prime.Defs

/-! Index type for the reciprocal dilogarithms in the prime family. -/

@[expose] public section

namespace Li2Project

abbrev OddPrime := {p : Nat.Primes // p.val ≠ 2}

end Li2Project
