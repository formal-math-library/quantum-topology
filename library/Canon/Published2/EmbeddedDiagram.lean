import Canon.FloerAnalysis.Diagram
import Canon.Manifold3.LinkDiagram
import Canon.Published2.BoundingDiscs

/-!
# Embedded Heegaard diagrams of links

An embedded Heegaard diagram of a link in a three-manifold is a diagram whose surface lies in the
manifold: it is the Heegaard surface of a splitting into two handlebodies, the lower circles bound
disjoint discs in the first handlebody and the upper circles bound disjoint discs in the second, all
of them off the link, the link crosses the surface at the basepoints, and its arcs in the two
handlebodies are unknotted.

## Main definitions

* `Published2.EmbeddedDiagram.IsEmbeddedDiagram o D z H₁ H₂ L ι`: the map `ι` makes the pointed
  diagram `D` with the second basepoints `z` an embedded diagram of the oriented link `L` on the
  splitting `(H₁, H₂)`.

The embedded diagrams of a three-manifold alone are `Published2.HeegaardDiagram.EmbeddedDiagram`.
-/

namespace Published2.EmbeddedDiagram

open Set FloerAnalysis BoundingDiscs
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The map `ι` makes the pointed diagram `D`, with the second family `z` of basepoints, an
**embedded Heegaard diagram** of the oriented link `L` in the oriented three-manifold `(M, o)`, on
the splitting `(H₁, H₂)`.

It embeds the surface of `D` smoothly as the Heegaard surface `H₁ ∩ H₂`, oriented as the boundary of
the handlebody `H₁`. The link meets the surface exactly in the basepoints, leaves `H₁` at the points
`z`, where it crosses the surface positively, and comes back at the basepoints `w` of `D`. The lower
circles bound pairwise disjoint smooth discs in `H₁` and the upper circles bound pairwise disjoint
smooth discs in `H₂`; these discs meet the surface only in the circles and do not meet the link, and
each piece of the surface off one family of circles holds one point `w` and one point `z`. The arcs
of the link in each handlebody can be pushed into the surface off the circles of that handlebody.

See more: zemke-link-cobordisms-functoriality p.12
Convention: the crossings, basepoints and arcs are those of `Manifold3.IsLinkDiagram`, where the link leaves `H₁` at the first of the two families that are given, here `z`. With one basepoint of each kind it is a doubly pointed diagram of a knot. -/
structure IsEmbeddedDiagram [T2Space M] (o : Manifold.Orientation (𝓡 3) M) (D : PointedDiagram)
    (z : Fin D.k → D.Surface) (H₁ H₂ : Set M) {l : ℕ} (L : Knot.Link (𝓡 3) M l)
    (ι : D.Surface → M) : Prop where
  /-- The surface of the diagram is the Heegaard surface, with its orientation. -/
  isSurface : HeegaardFloer.IsSurfaceComplexStructure o D.genus H₁ H₂ ι
  /-- The circles and the basepoints are a diagram of the link, which leaves `H₁` at `z`. -/
  isLinkDiagram : Manifold3.IsLinkDiagram D.genus D.k H₁ H₂
    (fun i => ι ∘ D.lower (Fin.cast (by have := D.d_add_one; omega) i))
    (fun i => ι ∘ D.upper (Fin.cast (by have := D.d_add_one; omega) i)) (ι ∘ z) (ι ∘ D.w) L
  /-- The lower circles bound disjoint discs in the first handlebody, off the link. -/
  lower : BoundDisjointDiscsIn (H₁ \ (H₂ ∪ L.carrier)) fun i => range (ι ∘ D.lower i)
  /-- The upper circles bound disjoint discs in the second handlebody, off the link. -/
  upper : BoundDisjointDiscsIn (H₂ \ (H₁ ∪ L.carrier)) fun i => range (ι ∘ D.upper i)

end Published2.EmbeddedDiagram
