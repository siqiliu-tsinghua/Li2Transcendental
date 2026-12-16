module

public import Li2Project.Orbit.Relations

/-! Change Betti columns by an integral matrix and carry polynomial relations with them. -/

@[expose] public noncomputable section

namespace Li2Project
open Matrix MvPolynomial

variable {ι κ : Type} [Fintype ι] {K : Type} [Field K] [Algebra K ℂ]

def entries (A : Matrix ι ι ℂ) (w : ι × ι) : ℂ := A w.1 w.2

def integralColumns (A : Matrix ι ι ℂ) (u : κ → ι → ℤ) (w : ι × κ) : ℂ :=
  (A *ᵥ (fun i => (u w.2 i : ℂ))) w.1

theorem PreservesOver.columns {A B : Matrix ι ι ℂ}
    (h : PreservesOver K (entries A) (entries B)) (u : κ → ι → ℤ) :
    PreservesOver K (integralColumns A u) (integralColumns B u) := by
  let f (w : ι × κ) : MvPolynomial (ι × ι) K := ∑ i, X (w.1,i) * C (u w.2 i : K)
  have he (P : Matrix ι ι ℂ) (w : ι × κ) : aeval (entries P) (f w) = integralColumns P u w := by
    simp [entries, integralColumns, f, mulVec, dotProduct]
  exact h.coordinates f (he A) (he B)

end Li2Project
