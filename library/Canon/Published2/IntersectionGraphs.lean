/-
The intersection graphs of two punctured spheres, as they are drawn on the spheres.
-/
import Canon.Knot.LabelledPairing
import Canon.Surface.EmbeddedSphereGraph

/-!
# Intersection graphs on two spheres

Two punctured spheres in a knot exterior meet in arcs. On each of the spheres, with its holes filled
by discs, the arcs are the edges of a graph whose vertices are the discs. The ends of the edges
around a vertex are labelled by the vertices of the other graph.

* `Published2.IntersectionGraphs.IsDrawing Γ G`: the graph `G` in the sphere is a drawing of the
  labelled graph `Γ`.
* `Published2.IntersectionGraphs.DrawnPair V W m n`: two labelled graphs with the same edges, each
  drawn on a sphere.
-/

open Knot Surface

namespace Published2.IntersectionGraphs

/-- The graph `G` in the sphere is a *drawing* of the labelled graph `Γ`. The darts of `G` are the
endpoints of `Γ`: the endpoint `(v, i)` is the start of a dart at the vertex `v`, and an edge of `G`
joins the endpoints that an edge of `Γ` joins. Around a positive vertex the labels increase in the
anticlockwise order of the darts, around a negative one in the clockwise order.

See more: Gordon and Luecke, Knots are determined by their complements (1989), Section 2
Convention: the sphere is seen from outside; the edges of `G` start at the centre of a vertex, and a disc about it may be taken for the fat vertex. -/
structure IsDrawing {V : Type*} {m : ℕ} (Γ : LabelledGraph V m)
    (G : EmbeddedSphereGraph V (V × ZMod m)) : Prop where
  /-- The endpoint `(v, i)` lies at `v`. -/
  base_eq : ∀ d, G.base d = d.1
  /-- The edges are those of the labelled graph. -/
  flip_eq : ∀ d, G.flip d = Γ.partner d
  /-- The labels follow each other in the sense given by the sign of the vertex. -/
  rotation_eq : ∀ d, G.rotation d = (d.1, if Γ.vertexSign d.1 = 1 then d.2 + 1 else d.2 - 1)

/-- The *intersection graphs* of two punctured spheres, drawn on the spheres: a graph with the
vertices `V` on the first sphere and a graph with the vertices `W` on the second, which have the
same edges and label each other. Around a vertex there are `m` endpoints of edges on the first
sphere and `n` on the second. The label of an endpoint is the vertex of the other graph at which the
same endpoint lies.

See more: Zufelt, Divisibility of great webs and reducible Dehn surgery, arXiv:1410.3442, Section 2.1
(after Culler, Gordon, Luecke and Shalen, 1987)
Convention: the vertices of a graph are the boundary circles of its surface, filled by discs; the 3-manifold that contains the surfaces, and closed curves in their intersection, are not recorded. -/
structure DrawnPair (V W : Type*) (m n : ℕ) where
  /-- The labelled graph on the first sphere. -/
  first : LabelledGraph V m
  /-- The labelled graph on the second sphere. -/
  second : LabelledGraph W n
  /-- The two graphs have the same edges and label each other. -/
  pairing : first.Pairing second
  /-- The graph in the first sphere. -/
  firstDrawing : EmbeddedSphereGraph V (V × ZMod m)
  /-- The graph in the second sphere. -/
  secondDrawing : EmbeddedSphereGraph W (W × ZMod n)
  isDrawing_first : IsDrawing first firstDrawing
  isDrawing_second : IsDrawing second secondDrawing

end Published2.IntersectionGraphs
