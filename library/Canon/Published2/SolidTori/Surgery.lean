/-
Surgery on a space along a family of disjoint open solid tori.
-/
import Canon.Published2.SolidTori.OpenFamily

/-!
# Surgery along open solid tori

Surgery on a 3-manifold along a framed link removes a tubular neighbourhood of each component and
puts it back so that its meridians are glued to the parallels of the component.  In terms of open
solid tori `S¹ × ℂ` around the components: the core circles are removed, and new open solid tori are
glued to what remains, the two circle coordinates being exchanged.  The cores of the new solid tori
are the components of the dual link.  No smoothness is asked, and the space can be of any kind.

## Main definition

* `Published2.SolidTori.IsSurgery T f T'`: the maps `f` and `T' i` present a space as the result of
  the surgery on another space along the open solid tori `T i`.
-/

open Topology

namespace Published2.SolidTori

/-- The maps `f` and `T' i : S¹ × ℂ → M` present the space `M` as the result of **surgery** on the
space `X` along the disjoint open solid tori `T i : S¹ × ℂ → X`: the map `f` embeds the complement
of the core circles `T i (S¹ × {0})` as an open subset of `M`; the maps `T' i` parametrise disjoint
open solid tori in `M`, whose core circles fill the rest of `M`; and on each open solid torus
without its core the map `f` exchanges the two circle coordinates:
`f (T i (z, r w)) = T' i (w, r z)` for `r > 0` and `z`, `w` on the unit circle.  So the parallels of
the components in `X` bound meridian discs of the new solid tori.

See more: gompf-scharlemann-thompson-property-2r p.3
Convention: the framed link is given by open solid tori around its components, the cross-section that the framing prescribes being the parallel `T i (S¹ × {1})`; no orientation is used; any number of components and any space, the source's case being a finite link in a 3-manifold. -/
structure IsSurgery {X M ι : Type*} [TopologicalSpace X] [TopologicalSpace M]
    (T : ι → Circle × ℂ → X) (f : {x : X // ∀ i z, T i (z, 0) ≠ x} → M)
    (T' : ι → Circle × ℂ → M) : Prop where
  /-- The solid tori along which the surgery is done are disjoint. -/
  isOpenFamily : IsOpenFamily T
  /-- The new solid tori are disjoint. -/
  isOpenFamily_new : IsOpenFamily T'
  /-- The complement of the cores is an open part of the result. -/
  isOpenEmbedding : IsOpenEmbedding f
  /-- The rest of the result consists of the cores of the new solid tori. -/
  range_eq : Set.range f = {y | ∀ i w, T' i (w, 0) ≠ y}
  /-- The two circle coordinates are exchanged. -/
  exchange (i : ι) (z w : Circle) (r : ℝ) (x : {x : X // ∀ i z, T i (z, 0) ≠ x}) :
    0 < r → x = T i (z, r * w) → f x = T' i (w, r * z)

end Published2.SolidTori
