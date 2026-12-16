module

public import Li2Project.Algebra.RootDegree
public import Li2Project.Dilog.PrimeLips

/-! The two coordinates above 2 recover π². Independence of the full
family shows that π itself has degree exactly two. -/

@[expose] public noncomputable section

namespace Li2Project
open OAI.NumberTheory.Transcendence IntermediateField Set

def primeLipField : IntermediateField qbar ℂ := adjoin qbar (range primeLips)

theorem pi_sq_of_two : piC ^ 2 = 2 * (li2 2 + upper 2) := by
  rw [li2_two,upper_two]
  ring

theorem primeLips_two (b : Bool) : primeLips (twoPrime,b) = branchValue b 2 := by
  simp [primeLips,twoPrime]

theorem pi_degree_of_lips {ι : Type*} {x : ι → ℂ} (hx : AlgebraicIndependent qbar x)
    {i j : ι} (hn : i ≠ j) (hi : x i = li2 2) (hj : x j = upper 2) :
    let K := adjoin qbar (range x)
    piC ^ 2 ∈ K ∧ piC ∉ K ∧ Module.finrank K (adjoin K ({piC} : Set ℂ)) = 2 := by
  let K := adjoin qbar (range x)
  have h : piC ^ 2 = 2 * (x i + x j) := by rw [hi,hj,pi_sq_of_two]
  have hp : piC ^ 2 ∈ K := by
    rw [h]
    exact K.mul_mem (K.natCast_mem 2) (K.add_mem (subset_adjoin _ _ (mem_range_self i))
      (subset_adjoin _ _ (mem_range_self j)))
  have hne : piC ∉ K := sqrt_sum_not_mem hx piC_ne_zero hn h
  exact ⟨hp,hne,finrank_two_of_sq_mem K hp hne⟩

theorem pi_primeLipField :
    piC ^ 2 ∈ primeLipField ∧ piC ∉ primeLipField ∧
      Module.finrank primeLipField (adjoin primeLipField ({piC} : Set ℂ)) = 2 :=
  pi_degree_of_lips primeLips_independent (fun h => Bool.false_ne_true (congrArg Prod.snd h))
    (primeLips_two false) (primeLips_two true)

theorem pi_degree_with_zetaAndL :
    let K := adjoin qbar (range (Sum.elim zetaAndL primeLips))
    piC ^ 2 ∈ K ∧ piC ∉ K ∧ Module.finrank K (adjoin K ({piC} : Set ℂ)) = 2 :=
  pi_degree_of_lips zetaAndL_with_primeLips
    (i := .inr (twoPrime,false)) (j := .inr (twoPrime,true))
    (by simp) (primeLips_two false) (primeLips_two true)

end Li2Project
