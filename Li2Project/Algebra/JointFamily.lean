module

public import Li2Project.Statements

/-! The two joint families share a single copy of π. -/

@[expose] public noncomputable section

namespace Li2Project

def pairLogs : Option Unit ⊕ Nat.Primes → ℂ :=
  Sum.elim (piPair catalan) (fun p => base (some p))

def joint : (Option Unit ⊕ Nat.Primes) ⊕ OddPrime → ℂ :=
  Sum.elim pairLogs (fun s => family (.inr s))

/-- Choose the boundary value separately at each rational argument of a family. -/
def ratValue (above : Bool) (q : ℚ) : ℂ :=
  if above then upper q else li2 q

end Li2Project
