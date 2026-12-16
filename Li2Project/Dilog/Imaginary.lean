module

public import Li2Project.Conditional.Imaginary
import Li2Project.Dilog.Joint

/-! Relation preservation for powers of the conjugation word. -/

public section

namespace Li2Project

theorem Imaginary.preserves_power (n : ℕ) :
    Preserves (Imaginary.entries Imaginary.P) (Imaginary.entries (Imaginary.U^n * Imaginary.P)) :=
  Imaginary.preserves_of_pairLogs pairLogs_independent n

end Li2Project
