module

import Li2Project.Catalan.NumberFieldAction

open Li2Project Li2Project.Symmetric Li2Project.Symmetric.Arithmetic Li2Project.Symmetric.Etale
open OAI.NumberTheory.Transcendence Curves Matrix

#check @frame_comparison
#check @frame_gal
#check @action_power
#check @ready
#check @LoopD.DQual
#print axioms Li2Project.Symmetric.Arithmetic.frame_comparison
#print axioms Li2Project.Symmetric.Arithmetic.restrict_chart
#print axioms Li2Project.Symmetric.Arithmetic.frame_gal
#print axioms Li2Project.Symmetric.Arithmetic.action_power
#print axioms Li2Project.Symmetric.Arithmetic.ready

example [FreeLine] [ProGalois] [CurveTopo] [Curves.Perfect] [CoverReady False]
    {K : IntermediateField ℚ ℂ} [NumberField K] (hi : Complex.I ∈ K) (d : LoopD.DQual)
    (f : MvPolynomial (Index × Index) K)
    (hf : MvPolynomial.aeval (fun i => (V hi).P.val i.1 i.2) f = 0)
    (e : ℤ_[2] →+* ℂ) (τ : GK K) :
    MvPolynomial.aeval (fun i =>
      ((V hi).P * GeneralLinearGroup.map (e.comp (ZHat.proj Schanuel.Kummer.two))
        ((V hi).gal τ)).val i.1 i.2) f = 0 :=
  d _ (ready hi) (continuous_gal hi) f hf Schanuel.Kummer.two e τ
