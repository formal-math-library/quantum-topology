/-
Images of links in thickened surfaces under maps of the surfaces.
-/
import Canon.Knot.OrientedSkeinTriple
import Canon.Lemmas.Virtual.UnorientedMoves

/-!
# Images of links in thickened surfaces

A map `f : S → S'` of surfaces gives the map `f × id` of the thickened surfaces `S × [0, 1]` and
`S' × [0, 1]`, which keeps the levels.  Links in thickened surfaces are compared along such maps.

A link is given here by a parametrization with numbered components.  An oriented link forgets the
numbering and the parameters and keeps the directions of its components; an unoriented link
forgets the directions too.

## Main definitions

* `Published3.SurfaceLink.IsImageUnder`: an oriented link is the image of another under `f × id`.
* `Published3.SurfaceLink.IsIsomorphic`: two oriented links in thickened surfaces differ by an
  orientation-preserving diffeomorphism of the surfaces.
* `Published3.SurfaceLink.IsIsomorphicUnoriented`: the same for unoriented links.
-/

open scoped Manifold ContDiff

namespace Published3.SurfaceLink

/-- The oriented link of `Q` is the image of the oriented link of `P` under `f × id`, for a map `f`
from the surface of `P` to the surface of `Q`.

The map `f × id` carries the components of the link of `P`, at their levels, to the components of
a link `L` in the thickened surface of `Q`, and the link of `Q` is `L` with its components
renumbered and reparametrized in their own directions.

See more: carter-kamada-saito-stable-equivalence p.2
Convention: the source's maps of surfaces are orientation-preserving embeddings and its links are drawn as diagrams; here `f` is any map for which the image is a link, and the link lies in the thickened surface, where `f × id` keeps the levels. -/
def IsImageUnder (P Q : Virtual.SurfaceLink) (f : P.S → Q.S) : Prop :=
  ∃ (L : Knot.Link (Q.model.prod (𝓡∂ 1)) (Q.S × unitInterval) Q.n) (e : Fin Q.n ≃ Fin P.n),
    (∀ i t, L i t = (f (P.link (e i) t).1, (P.link (e i) t).2)) ∧ L.IsReparametrization Q.link

/-- Two oriented links in thickened surfaces are isomorphic: there is an orientation-preserving
diffeomorphism `f` of the first surface onto the second such that the second oriented link is the
image of the first under `f × id`.

See more: standard textbooks
Convention: the diffeomorphism of the thickened surfaces has product form, so the levels of the link are kept; an isotopy of the link is a separate move. -/
def IsIsomorphic (P Q : Virtual.SurfaceLink) : Prop :=
  ∃ f : P.S ≃ₘ⟮P.model, Q.model⟯ Q.S,
    P.orientation.Preserves Q.orientation f ∧ IsImageUnder P Q f

/-- Two links in thickened surfaces are isomorphic as unoriented links: after the reversal of some
of the components of the first link they are isomorphic as oriented links.

See more: standard notion (unoriented links in thickened surfaces up to orientation-preserving diffeomorphisms)
See more: budney-jsj-knot-complements p.3
Convention: the second source compares links of the 3-sphere, whose components it matches up to their directions; here the links lie in thickened surfaces and the diffeomorphism has product form. -/
def IsIsomorphicUnoriented (P Q : Virtual.SurfaceLink) : Prop :=
  ∃ ε : Fin P.n → Bool, IsIsomorphic (P.reorient ε) Q

end Published3.SurfaceLink
