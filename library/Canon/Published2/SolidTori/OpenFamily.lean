/-
Families of disjoint open solid tori in a space.
-/
import Mathlib.Analysis.Complex.Circle

/-!
# Disjoint open solid tori

The open solid torus is `S¹ × ℂ`, a plane bundle over the circle.  An open tubular neighbourhood of
a link in a space `X` is a family of disjoint open solid tori in `X` with the components of the link
as cores.  Given with its parametrisation it is also a framing of the link: the parallel of a
component is the image of `S¹ × {1}`.

## Main definitions

* `Published2.SolidTori.IsOpenFamily T`: the maps `T i` parametrise disjoint open solid tori.
-/

open Topology

namespace Published2.SolidTori

/-- The maps `T i : S¹ × ℂ → X` parametrise disjoint **open solid tori** in the space `X`: each of
them is an open embedding, and the images of different ones are disjoint.  Their union is an open
tubular neighbourhood of the link with the components `T i (S¹ × {0})`.

See more: purcell-hyperbolic-knot-theory p.14
See more: cfw-positivity-universal-pairing p.80
See more: clay-rolfsen-ordered-groups p.11
Convention: an open solid torus is parametrised by the circle times the whole complex plane; any number of components and any space, the source's links being in the 3-sphere. -/
structure IsOpenFamily {X ι : Type*} [TopologicalSpace X] (T : ι → Circle × ℂ → X) : Prop where
  /-- Each map is a homeomorphism onto an open subset of the space. -/
  isOpenEmbedding (i : ι) : IsOpenEmbedding (T i)
  /-- Different solid tori do not meet. -/
  disjoint : Pairwise fun i j => Disjoint (Set.range (T i)) (Set.range (T j))

end Published2.SolidTori
