import Canon.RepresentationTheory.Categorification.KLR.GradedRes

noncomputable section

open CategoryTheory QuiverHecke TensorProduct

universe v

namespace SimpleGraph

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k]

namespace KlrParabolicInclusion

variable {ν ν' μ : I →₀ ℕ} {h : ν + ν' = μ} (ι : G.KlrParabolicInclusion k ν ν' μ h)

/-- `k` acts on `Ind N = R(μ) ⊗_{R(ν)⊗R(ν′)} N` through `k → R(μ)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered. -/
@[instance_reducible]
def indModuleK (N : G.GradedKlrPairModule.{v} k ν ν') :
    Module k (ι.ind.obj ((forgetPair G k ν ν').obj N)) :=
  Module.compHom _ (algebraMap k (G.KlrHull k μ.degree))

attribute [local instance] indModuleK

/-- The grading of `Ind N`, pinned: `(Ind N)_d` is the `k`-span of the `a ⊗ n` with `a ∈ R(μ)_e`,
`n ∈ N_f`, `e + f = d` (no shift). `gradedInd` is built with this grading.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (following Proposition 2.16). -/
def indGrading (N : G.GradedKlrPairModule.{v} k ν ν') (d : ℤ) :
    Submodule k (ι.ind.obj ((forgetPair G k ν ν').obj N)) :=
  Submodule.span k {y | ∃ (e f : ℤ) (a : G.KlrHull k μ.degree) (n : N.carrier), e + f = d ∧
    a ∈ G.klrGradedPart k μ.degree e ∧ n ∈ N.grading f ∧
    y = Submodule.Quotient.mk (p := NonUnitalRingHom.inducedRelations ι.ringHom N.carrier)
      (a ⊗ₜ[ℤ] n)}

end KlrParabolicInclusion

section Internal

variable (G k)

/-- The pinned grading of `Ind N` is internal, for every `ι` and `N`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered (following Proposition 2.16). -/
def IndGradingInternal : Prop :=
  ∀ (ν ν' μ : I →₀ ℕ) (h : ν + ν' = μ) (ι : G.KlrParabolicInclusion k ν ν' μ h)
    (N : G.GradedKlrPairModule.{v} k ν ν'), DirectSum.IsInternal (ι.indGrading N)

end Internal

end SimpleGraph
