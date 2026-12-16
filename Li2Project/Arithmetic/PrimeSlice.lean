module

public import Li2Project.Arithmetic.PrimeFraction

/-! The new coordinates at denominator p are indexed by the primes below p. -/

@[expose] public noncomputable section

namespace Li2Project.PrimeSlice

abbrev Below (p : Nat.Primes) := ↥(primesThrough (p.val - 1))

variable {p : Nat.Primes}

theorem mem_below (r p : Nat.Primes) :
    r ∈ primesThrough (p.val - 1) ↔ r.val < p.val := by
  rw [mem_primesThrough]
  have := p.property.pos
  omega

theorem lt (r : Below p) : r.val.val < p.val :=
  (mem_below _ p).mp r.property

def points (p : Nat.Primes) : Set ℚ :=
  {q | ∃ a : ℕ, 0 < a ∧ a < p.val ∧ q = (a : ℚ) / p.val}

def project (p : Nat.Primes) : SymbolSpace →ₗ[ℚ] (Below p → ℚ) :=
  LinearMap.funLeft ℚ ℚ (fun r => (r.val, p))

def row (p : Nat.Primes) (q : ℚ) : Below p → ℚ := project p (liSymbol q)

theorem project_wedge (r : Below p) :
    project p (primeWedge (r.val,p)) = Pi.basisFun ℚ (Below p) r := by
  funext s
  rw [project, LinearMap.funLeft_apply, primeWedge_eval (lt r) (lt s),
    Pi.basisFun_apply, Pi.single_apply]
  simp [eq_comm]

theorem project_lower {n : ℕ} (hn : n < p.val) {x : SymbolSpace}
    (hx : x ∈ primeSymbolSpan n) : project p x = 0 := by
  rw [primeSymbolSpan_eq_coordSpan] at hx
  suffices coordSpan n ≤ LinearMap.ker (project p) from LinearMap.mem_ker.mp (this hx)
  apply Submodule.span_le.mpr
  rintro _ ⟨u, rfl⟩
  obtain ⟨hu,hun⟩ := mem_pairsThrough.mp u.property
  apply LinearMap.mem_ker.mpr
  funext s
  have he : u.val ≠ (s.val,p) := by
    intro he
    rw [he] at hun
    exact hn.not_ge hun
  exact (primeWedge_eval (u := u.val) (v := (s.val,p)) hu (lt s)).trans (ite_eq_right he)

theorem row_lower {r : Nat.Primes} (hr : r.val < p.val) {q : ℚ} (hq : q ∈ points r) :
    row p q = 0 := by
  obtain ⟨a,ha,hl,rfl⟩ := hq
  exact project_lower hr (liSymbol_mem_primeSymbolSpan r.property le_rfl ha hl)

theorem span_row (p : Nat.Primes) :
    Submodule.span ℚ (row p '' points p) = ⊤ := by
  let W := Submodule.span ℚ (row p '' points p)
  have hs : primeSymbolSpan p.val ≤ Submodule.comap (project p) W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, hr, h, a, ha, hl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    rcases h.eq_or_lt with rfl | he
    · exact Submodule.subset_span ⟨_, ⟨a, ha, hl, rfl⟩, rfl⟩
    · rw [project_lower he (liSymbol_mem_primeSymbolSpan hr le_rfl ha hl)]
      exact W.zero_mem
  apply top_unique
  rw [← (Pi.basisFun ℚ (Below p)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨r, rfl⟩
  rw [← project_wedge]
  exact hs (vWedge_mem_primeSymbolSpan le_rfl _ r.val.property.pos (lt r))

end Li2Project.PrimeSlice
