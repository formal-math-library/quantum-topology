import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Wellposed

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace ClusterEnsemble.LatticeSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] (s : LatticeSeed I Λ)

/-- `A_{|i|}`: the positive space with coordinate groupoid `G_{|i|}` (the component of `i` in the
free groupoid on seed cluster steps, mutations at `k ∉ I₀` and seed isomorphisms, modulo the
transformations trivial on the seed X-tori AND on the seed A-tori), and functor `t ↦ A_t`,
`e ↦ e^a` (`ClusterStep.aIso`). No hypothesis on `i`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, unnumbered,
pdf p. 9, where the A-space of a seed class is defined as a positive space over the cluster
modular groupoid.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.1, Lemma 2.1,
pdf p. 16.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
def aPositiveSpace : PositiveSpace.{0} where
  G := ClusterModularGroupoid.Component s
  ψ := ObjectProperty.ι _ ⋙ CategoryTheory.Quotient.lift TrivialHomRel
    (Quiver.FreeGroupoid.lift
      { obj := fun t => (t.aPositive : PositiveTorus.Birational)
        map := fun e => ClusterStep.aIso e })
    (by
      intro _ _ _ _ h
      exact aFree_respects _ _ _ _ h)

/-- `X_{|i|}`: the positive space with coordinate groupoid `G_{|i|}` and functor `t ↦ X_t`,
`e ↦ e^x` (`ClusterStep.xIso`). No hypothesis on `i`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, unnumbered,
pdf p. 9, where the X-space of a seed class is defined as a positive space over the cluster
modular groupoid.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.1, Lemma 2.1,
pdf p. 16.
Catalogue: qt-con-a-and-x-positive-spaces-of-a-seed-class. -/
def xPositiveSpace : PositiveSpace.{0} where
  G := ClusterModularGroupoid.Component s
  ψ := ObjectProperty.ι _ ⋙ CategoryTheory.Quotient.lift TrivialHomRel
    (Quiver.FreeGroupoid.lift
      { obj := fun t => (t.xPositive : PositiveTorus.Birational)
        map := fun e => ClusterStep.xIso e })
    (by
      intro _ _ _ _ h
      exact xFree_respects _ _ _ _ h)

end ClusterEnsemble.LatticeSeed
