/-
Isotopy of links in a thickened surface.
-/
import Canon.Virtual.SurfaceLink

/-!
# Isotopy of links in a thickened surface

Two links in the same thickened closed oriented surface are isotopic when a smooth isotopy carries
the one to the other, as oriented links.  This is the first of the moves which generate stable
equivalence of links in thickened surfaces.

## Main definitions

* `Virtual.SurfaceLink.IsIsotopic`: two links in the same thickened surface are isotopic.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Virtual

namespace SurfaceLink

variable (P : SurfaceLink)

/-- The pair with the same oriented surface as `P` and with another link `L` of as many components,
which lies in the interior and meets every component of the thickened surface. -/
def withLink (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (h₁ : ∀ i t, ((L i t).2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x) : SurfaceLink :=
  { P with link := L, mem_interior := h₁, meets := h₂ }

/-- Two links in thickened surfaces are isotopic as oriented links: they lie in the same thickened
oriented surface and a smooth family of parametrized links in the thickened surface joins the
first, with its components suitably relabelled, to the second.

A component of an oriented link comes with a direction, that of its parametrization.  A change of
parametrization in the same direction gives the same oriented link up to isotopy; a reversed
component gives another oriented link, which may or may not be isotopic to the first.  Isotopy of
unoriented links is this relation preceded by the reversal of some components.

See more: kuperberg-what-is-a-virtual-link p.5
See more: kuperberg-what-is-a-virtual-link p.1
See more: kuperberg-what-is-a-virtual-link p.2
See more: cdm-vassiliev-book p.19
Convention: links are oriented, as for oriented virtual links; the components are not numbered, so the isotopy may be preceded by a relabelling; the links at the two ends lie in the interior of the thickened surface, the intermediate links are links in the product of the surface with the closed unit interval, which gives the same relation. -/
def IsIsotopic (Q : SurfaceLink) : Prop :=
  ∃ (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (h₁ : ∀ i t, ((L i t).2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x),
    P.link.Equivalent L ∧ Q = P.withLink L h₁ h₂

end SurfaceLink

end Virtual
