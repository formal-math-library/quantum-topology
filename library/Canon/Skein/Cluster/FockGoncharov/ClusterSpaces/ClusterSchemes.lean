import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Loci
import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Existence
import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Schemes
import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.TransitionBound

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace ClusterEnsemble.LatticeSeed

open AlgebraicGeometry.PositiveSpace

variable {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]

/-- The cluster A-scheme `A*` of the seed `s`: the tori of the positive space `A_{|i|}` glued along
the opens `transitionDomain c d` (the largest opens on which the transitions `ψ_f` are open
immersions) at the object of `s`, with its charts. A scheme over `ℤ`, integral, possibly not
separated: a prescheme in the source's words. Not a feed's cluster A-variety (the affine closure).
Departure from the source: one torus for each pair `(α, f : α ⟶ α₀)` (`α₀` the object of `s`),
not one for each object `α`; between two pairs there is exactly one transition, where a loop
at `α` (an element of the cluster modular group) would otherwise glue `H_α` to itself; the two
readings agree when the groupoid has trivial fundamental group; the cost is one chart for each
arrow `α ⟶ α₀`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10
(the gluing of the tori into the cluster A-scheme); §1.1, pdf p. 4 (the cluster variety of a
feed as an affine closure).
Catalogue: qt-con-cluster-a-and-x-varieties. -/
def aClusterSchemeGlued (s : LatticeSeed I Λ) :
    (aPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩ :=
  PositiveSpace.gluedScheme (aPositiveSpace s) ⟨⟨⟨s⟩⟩, rfl⟩

/-- The cluster X-scheme `X*` of the seed `s`: the tori of the positive space `X_{|i|}` glued along
the opens `transitionDomain c d` at the object of `s`, with its charts. A scheme over `ℤ`,
integral, possibly not separated. Not a feed's cluster X-variety (the affine closure).
Departure from the source: one torus for each pair `(α, f : α ⟶ α₀)` (`α₀` the object of `s`),
not one for each object `α`; between two pairs there is exactly one transition, where a loop
at `α` (an element of the cluster modular group) would otherwise glue `H_α` to itself; the two
readings agree when the groupoid has trivial fundamental group; the cost is one chart for each
arrow `α ⟶ α₀`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10
(the gluing of the tori into the cluster X-scheme); §1.1 (the cluster variety of a feed as an
affine closure).
Catalogue: qt-con-cluster-a-and-x-varieties. -/
def xClusterSchemeGlued (s : LatticeSeed I Λ) :
    (xPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩ :=
  PositiveSpace.gluedScheme (xPositiveSpace s) ⟨⟨⟨s⟩⟩, rfl⟩

/-- The cluster A-scheme: every gluing `G` of `A_{|i|}` at the object of `s` receives exactly one
chart-compatible morphism from `aClusterSchemeGlued s` (an isomorphism, `GluedScheme.iso`).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10
(the cluster A-scheme as the gluing of the tori).
Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem aClusterSchemeGlued_existsUnique (s : LatticeSeed I Λ)
    (G : (aPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩) :
    ∃! f : GluedScheme.toScheme (aClusterSchemeGlued s) ⟶ GluedScheme.toScheme G,
      ∀ c, GluedScheme.chart (aClusterSchemeGlued s) c ≫ f = GluedScheme.chart G c :=
  ⟨(GluedScheme.iso (aClusterSchemeGlued s) G).hom,
    GluedScheme.chart_iso_hom (aClusterSchemeGlued s) G,
    fun f hf => GluedScheme.eq_iso_hom (aClusterSchemeGlued s) G f hf⟩

/-- The cluster X-scheme: every gluing `G` of `X_{|i|}` at the object of `s` receives exactly one
chart-compatible morphism from `xClusterSchemeGlued s` (an isomorphism, `GluedScheme.iso`).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10,
where the cluster X-variety is obtained by gluing the seed tori along the cluster transformations;
here this is stated as uniqueness of the chart-compatible morphism out of the glued scheme.
Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem xClusterSchemeGlued_existsUnique (s : LatticeSeed I Λ)
    (G : (xPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩) :
    ∃! f : GluedScheme.toScheme (xClusterSchemeGlued s) ⟶ GluedScheme.toScheme G,
      ∀ c, GluedScheme.chart (xClusterSchemeGlued s) c ≫ f = GluedScheme.chart G c :=
  ⟨(GluedScheme.iso (xClusterSchemeGlued s) G).hom,
    GluedScheme.chart_iso_hom (xClusterSchemeGlued s) G,
    fun f hf => GluedScheme.eq_iso_hom (xClusterSchemeGlued s) G f hf⟩

/-- The cluster A-scheme of every seed exists: the type `(aPositiveSpace s).GluedScheme _` is
inhabited, by `aClusterSchemeGlued s`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the cluster varieties are built by gluing the seed tori.
Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem nonempty_aClusterScheme (s : LatticeSeed I Λ) :
    Nonempty ((aPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩) :=
  ⟨aClusterSchemeGlued s⟩

/-- The cluster X-scheme of every seed exists: the type `(xPositiveSpace s).GluedScheme _` is
inhabited, by `xClusterSchemeGlued s`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the cluster varieties are built by gluing the seed tori.
Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem nonempty_xClusterScheme (s : LatticeSeed I Λ) :
    Nonempty ((xPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩) :=
  ⟨xClusterSchemeGlued s⟩

/-- The A-term glued under the hypothesis that the transition domains of `A_{|i|}` are non-empty
(a hypothesis that always holds) is `aClusterSchemeGlued s`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem aClusterSchemeOfNonempty_eq (s : LatticeSeed I Λ)
    (h : ∀ c d : Σ α : (aPositiveSpace s).G, α ⟶ ⟨⟨⟨s⟩⟩, rfl⟩,
      Nonempty (transitionDomain c d)) :
    aClusterSchemeOfNonempty s h = aClusterSchemeGlued s :=
  rfl

/-- The X-term glued under the hypothesis that the transition domains of `X_{|i|}` are non-empty
(a hypothesis that always holds) is `xClusterSchemeGlued s`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem xClusterSchemeOfNonempty_eq (s : LatticeSeed I Λ)
    (h : ∀ c d : Σ α : (xPositiveSpace s).G, α ⟶ ⟨⟨⟨s⟩⟩, rfl⟩,
      Nonempty (transitionDomain c d)) :
    xClusterSchemeOfNonempty s h = xClusterSchemeGlued s :=
  rfl

/-- The A-term read through a gluing of every positive space, taken to be
`PositiveSpace.gluedScheme`, is `aClusterSchemeGlued s`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem aClusterSchemeOf_gluedScheme (s : LatticeSeed I Λ) :
    aClusterSchemeOf PositiveSpace.gluedScheme s = aClusterSchemeGlued s :=
  rfl

/-- The X-term read through a gluing of every positive space, taken to be
`PositiveSpace.gluedScheme`, is `xClusterSchemeGlued s`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem xClusterSchemeOf_gluedScheme (s : LatticeSeed I Λ) :
    xClusterSchemeOf PositiveSpace.gluedScheme s = xClusterSchemeGlued s :=
  rfl

/-- Rank one: the X-term glued with no hypothesis from the standing monomial gluing is
`xClusterSchemeGlued s`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem xClusterSchemeGluedOfRankOne_eq (s : LatticeSeed (Fin 1) Λ) :
    xClusterSchemeGluedOfRankOne s = xClusterSchemeGlued s :=
  rfl

end ClusterEnsemble.LatticeSeed
