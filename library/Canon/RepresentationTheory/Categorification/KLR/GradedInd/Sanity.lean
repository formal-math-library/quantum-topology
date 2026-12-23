import Canon.RepresentationTheory.Categorification.KLR.GradedInd

noncomputable section

open CategoryTheory QuiverHecke TensorProduct

namespace KLR.GradedInd.Sanity

open SimpleGraph SimpleGraph.KlrParabolicInclusion

universe v

attribute [local instance] indModuleK

/-- KILLER ROW (shifted grading) on the bare `gradedInd`: its grading IS `ι.indGrading N`. -/
theorem gradedInd_grading_row {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k]
    {ν ν' μ : I →₀ ℕ} {h : ν + ν' = μ} (ι : G.KlrParabolicInclusion k ν ν' μ h)
    (N : G.GradedKlrPairModule.{v} k ν ν') (d : ℤ) :
    (ι.gradedInd N).grading d = ι.indGrading N d :=
  rfl

/-- Row on the bare `gradedInd`: forgetting the grading gives the library's `ι.ind` of `N`. -/
theorem gradedInd_carrier_row {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k]
    {ν ν' μ : I →₀ ℕ} {h : ν + ν' = μ} (ι : G.KlrParabolicInclusion k ν ν' μ h)
    (N : G.GradedKlrPairModule.{v} k ν ν') :
    (ι.gradedInd N).carrier = ι.ind.obj ((forgetPair G k ν ν').obj N) :=
  rfl

/-- `IndGradingInternal` at one vertex over `ℚ`, as the Prop states it. -/
theorem indGradingInternal_oneVertex : (⊥ : SimpleGraph (Fin 1)).IndGradingInternal.{0} ℚ :=
  indGradingInternal _ _

end KLR.GradedInd.Sanity
