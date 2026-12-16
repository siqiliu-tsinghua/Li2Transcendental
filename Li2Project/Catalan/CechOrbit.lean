module

public import Li2Project.Catalan.CechComparison
public import Li2Project.Catalan.Orbit
public import Li2Project.Algebra.Base
import Li2Project.Bridge.PathInputs

/-!
The arithmetic orbit in coordinates on the dual of the relative square
plus the dual of H¹ of the multiplicative group.
-/

public section

namespace Li2Project.Symmetric.Cellular
open OAI.NumberTheory.Transcendence Curves Matrix Groups
open Arithmetic

attribute [local instance] Bridge.freeLine Bridge.proGalois Bridge.curveTopo
  Bridge.perfect Bridge.coverReady

/-- Right stability over the algebraic numbers in the transported frame,
including the Tate line. -/
theorem relative_orbit :
    letI : FreeLine := Bridge.freeLine
    letI : ProGalois := Bridge.proGalois
    ∃ r : pairCell.Frames embedding 2 Index,
      r.hsys.dual = PB.toSys ∧ MumfordTate.HGeometric (pathTate r) ∧
      readPair (entries (pathTate r).P.val) = piPair (catalan : ℂ) ∧
      (∀ (e : ℤ_[2] →+* ℂ) (u : GL Total ℂ), u ∈ rationalGroup e →
        Preserves (entries (pathTate r).P.val) (entries ((pathTate r).P.val * u.val))) ∧
      (∀ (σ : Gal(ℂ/ℚ)), KummerChoice σ → ∀ n : ℕ,
        readPair (entries ((pathTate r).P.val * totalG σ 1 ^ n)) = piPair (moved σ n)) := by
  obtain ⟨r, hr, hg, he⟩ := direct_sum_comparison
  refine ⟨r, hr, hg, ?_, ?_, ?_⟩
  · rw [he, readPair_base]
  · intro e u hu
    rw [he]
    exact preserves_rationalGroup e Bridge.pathStability hu
  · intro σ hs n
    rw [he, readPair_power hs]

end Li2Project.Symmetric.Cellular

namespace Li2Project
open OAI.NumberTheory.Transcendence Curves
open Li2Project.Symmetric Li2Project.Symmetric.Arithmetic Li2Project.Symmetric.Cellular

attribute [local instance] Bridge.freeLine Bridge.proGalois

/-- Additional derivation through the actual relative Čech frames. -/
theorem t4_relative : T4 := by
  obtain ⟨σ, hs⟩ := exists_kummerChoice
  obtain ⟨r, _, _, hbase, hpres, hpow⟩ := relative_orbit
  apply piPair_of_orbit piC_transcendental (moved σ) (moved_injective hs)
  intro n
  have h := preserves_readPair (hpres emb _ (GLline_mem_rational hs n))
  rw [hbase, GLline_val, ← totalG_pow, hpow σ hs n] at h
  exact h

end Li2Project
