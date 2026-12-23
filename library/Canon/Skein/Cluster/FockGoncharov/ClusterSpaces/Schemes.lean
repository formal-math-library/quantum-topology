import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Glued
import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Action

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace ClusterEnsemble.LatticeSeed

open AlgebraicGeometry.PositiveSpace

variable {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]

/-- The cluster A-scheme `A*` of the seed `s`: the tori of the positive space `A_{|i|}` glued
along the opens `transitionDomain c d` by the open immersions `transitionOn c d`, given that every
`transitionDomain c d` of `A_{|i|}` at the object of `s` is non-empty (`h`; necessary by
`nonempty_aClusterScheme_iff`, not proved here for every seed). A scheme over `ℤ` (charts
`Spec ℤ[Λ°_t]`, transitions read on `ℚ(Λ°_t)`), possibly not separated: a prescheme in
the paper's words. It is not a feed's cluster A-variety, the spectrum of the ring of regular
functions (the affine closure, pdf p. 4).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10,
where the A-space is obtained by gluing the seed tori along the cluster transformations.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def aClusterSchemeOfNonempty (s : LatticeSeed I Λ)
    (h : ∀ c d : Σ α : (aPositiveSpace s).G, α ⟶ ⟨⟨⟨s⟩⟩, rfl⟩,
      Nonempty (transitionDomain c d)) : (aPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩ :=
  gluedSchemeOfNonempty h

/-- The cluster X-scheme `X*` of the seed `s`: the tori of the positive space `X_{|i|}` glued
along the opens `transitionDomain c d`, given that every one of them is non-empty (`h`; necessary
by `nonempty_xClusterScheme_iff`). A scheme over `ℤ`, possibly not separated; not
a feed's cluster X-variety (the affine closure, pdf p. 4).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10,
where the X-space is obtained by gluing the seed tori along the cluster transformations.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def xClusterSchemeOfNonempty (s : LatticeSeed I Λ)
    (h : ∀ c d : Σ α : (xPositiveSpace s).G, α ⟶ ⟨⟨⟨s⟩⟩, rfl⟩,
      Nonempty (transitionDomain c d)) : (xPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩ :=
  gluedSchemeOfNonempty h

/-- The cluster A-scheme of `s` exists exactly when every transition domain of `A_{|i|}` at the
object of `s` is non-empty.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
on gluing the tori of a positive space into a scheme.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem nonempty_aClusterScheme_iff (s : LatticeSeed I Λ) :
    Nonempty ((aPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩) ↔
      ∀ c d : Σ α : (aPositiveSpace s).G, α ⟶ ⟨⟨⟨s⟩⟩, rfl⟩, Nonempty (transitionDomain c d) :=
  nonempty_gluedScheme_iff

/-- The cluster X-scheme of `s` exists exactly when every transition domain of `X_{|i|}` at the
object of `s` is non-empty.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the scheme attached to a positive space is glued from its tori along the transition maps.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem nonempty_xClusterScheme_iff (s : LatticeSeed I Λ) :
    Nonempty ((xPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩) ↔
      ∀ c d : Σ α : (xPositiveSpace s).G, α ⟶ ⟨⟨⟨s⟩⟩, rfl⟩, Nonempty (transitionDomain c d) :=
  nonempty_gluedScheme_iff

/-- ⸤The⸥ cluster A-scheme: every term of `(aPositiveSpace s).GluedScheme _` receives exactly one
chart-compatible morphism from `aClusterSchemeOfNonempty s h` (an isomorphism).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem aClusterSchemeOfNonempty_existsUnique (s : LatticeSeed I Λ)
    (h : ∀ c d : Σ α : (aPositiveSpace s).G, α ⟶ ⟨⟨⟨s⟩⟩, rfl⟩,
      Nonempty (transitionDomain c d))
    (G : (aPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩) :
    ∃! f : GluedScheme.toScheme (aClusterSchemeOfNonempty s h) ⟶ GluedScheme.toScheme G,
      ∀ c, GluedScheme.chart (aClusterSchemeOfNonempty s h) c ≫ f = GluedScheme.chart G c :=
  ⟨(GluedScheme.iso (aClusterSchemeOfNonempty s h) G).hom,
    GluedScheme.chart_iso_hom (aClusterSchemeOfNonempty s h) G,
    fun f hf => GluedScheme.eq_iso_hom (aClusterSchemeOfNonempty s h) G f hf⟩

/-- ⸤The⸥ cluster X-scheme: every term of `(xPositiveSpace s).GluedScheme _` receives exactly one
chart-compatible morphism from `xClusterSchemeOfNonempty s h` (an isomorphism).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem xClusterSchemeOfNonempty_existsUnique (s : LatticeSeed I Λ)
    (h : ∀ c d : Σ α : (xPositiveSpace s).G, α ⟶ ⟨⟨⟨s⟩⟩, rfl⟩,
      Nonempty (transitionDomain c d))
    (G : (xPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩) :
    ∃! f : GluedScheme.toScheme (xClusterSchemeOfNonempty s h) ⟶ GluedScheme.toScheme G,
      ∀ c, GluedScheme.chart (xClusterSchemeOfNonempty s h) c ≫ f = GluedScheme.chart G c :=
  ⟨(GluedScheme.iso (xClusterSchemeOfNonempty s h) G).hom,
    GluedScheme.chart_iso_hom (xClusterSchemeOfNonempty s h) G,
    fun f hf => GluedScheme.eq_iso_hom (xClusterSchemeOfNonempty s h) G f hf⟩

/-- A gluing of every positive space at every object, from the non-emptiness of every transition
domain of every positive space: the hypothesis `glue` of `aClusterSchemeOf`, `xClusterSchemeOf`,
reduced to that fact.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the scheme attached to a positive space is glued from its tori along the transition maps.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def glueOfNonempty
    (h : ∀ (X : PositiveSpace.{0}) (α₀ : X.G) (c d : Σ α : X.G, α ⟶ α₀),
      Nonempty (transitionDomain c d)) :
    ∀ (X : PositiveSpace.{0}) (α₀ : X.G), X.GluedScheme α₀ :=
  fun X α₀ => gluedSchemeOfNonempty (h X α₀)

/-- Under the non-emptiness of every transition domain of every positive space, the A-term read
through `glueOfNonempty` is the A-term glued here.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem aClusterSchemeOf_glueOfNonempty
    (h : ∀ (X : PositiveSpace.{0}) (α₀ : X.G) (c d : Σ α : X.G, α ⟶ α₀),
      Nonempty (transitionDomain c d)) (s : LatticeSeed I Λ) :
    aClusterSchemeOf (glueOfNonempty h) s = aClusterSchemeOfNonempty s (h _ _) :=
  rfl

/-- Under the non-emptiness of every transition domain of every positive space, the X-term read
through `glueOfNonempty` is the X-term glued here.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem xClusterSchemeOf_glueOfNonempty
    (h : ∀ (X : PositiveSpace.{0}) (α₀ : X.G) (c d : Σ α : X.G, α ⟶ α₀),
      Nonempty (transitionDomain c d)) (s : LatticeSeed I Λ) :
    xClusterSchemeOf (glueOfNonempty h) s = xClusterSchemeOfNonempty s (h _ _) :=
  rfl

/-- Rank one: every transition domain of `X_{|i|}` is non-empty, since a gluing stands
(`xClusterSchemeOfRankOne`, all of whose transitions are monomial).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4,
where the scheme attached to a positive space is glued from its tori along the transition maps.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem nonempty_transitionDomain_rankOne (s : LatticeSeed (Fin 1) Λ)
    (c d : Σ α : (xPositiveSpace s).G, α ⟶ ⟨⟨⟨s⟩⟩, rfl⟩) :
    Nonempty (transitionDomain c d) :=
  GluedScheme.nonempty_transitionDomain (xClusterSchemeOfRankOne s) c d

/-- Rank one: the cluster X-scheme of `s` glued along the transition domains, with no hypothesis.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10,
where the cluster X-variety of a seed is defined by this gluing.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def xClusterSchemeGluedOfRankOne (s : LatticeSeed (Fin 1) Λ) :
    (xPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩ :=
  xClusterSchemeOfNonempty s (nonempty_transitionDomain_rankOne s)

end ClusterEnsemble.LatticeSeed
