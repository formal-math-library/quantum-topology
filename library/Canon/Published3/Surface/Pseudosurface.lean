import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Relation

/-!
# Two-dimensional pseudomanifolds

A surface that is cut into faces by edges and vertices is recorded by its incidences: the set `ends
e` of the vertices at which the edge `e` ends, and the set `sides f` of the edges that bound the
face `f`. With coefficients modulo two no orientations are needed.

## Main definitions

* `Published3.IsPseudosurfaceWithBoundary ends sides`: the incidences are those of a two-dimensional
  pseudomanifold with boundary.
* `Published3.coboundaryModTwo sides`: the coboundary of a function on the edges with values in the
  integers modulo two; `coboundaryModTwo ends` is the coboundary of a function on the vertices.
-/

namespace Published3

variable {V E F : Type*}

open scoped Classical in
/-- The vertices `V`, the edges `E` and the faces `F`, with the two ends of each edge and the sides
of each face, form a **pseudosurface with boundary**, that is, a two-dimensional pseudomanifold with
boundary. There is a face; every face has sides, which form a closed curve, an even number of them
ending at each vertex; every edge is a side of one or two faces; and the surface is strongly
connected: one can get from any vertex to any other along edges, and from any face to any other
across edges. The edges that are a side of one face only form the boundary, which may be empty.

See more: standard notion (pseudomanifolds with boundary)
See more: fomin-shapiro-thurston-triangulated-surfaces p.10
See more: izmestiev-joswig-branched-coverings-triangulations p.14
Convention: with boundary, so an edge is a side of at most two faces, and of exactly two when the boundary is empty; finitely or infinitely many cells; the faces may be polygons, not only triangles, and the sides of a face are only asked to form a cycle modulo two; strongly connected; vertices may be singular. -/
structure IsPseudosurfaceWithBoundary (ends : E → Finset V) (sides : F → Finset E) : Prop where
  /-- There is a face. -/
  nonempty : Nonempty F
  /-- Every face has a side. -/
  sides_nonempty : ∀ f, (sides f).Nonempty
  /-- Every edge is a side of a face. -/
  exists_mem_sides : ∀ e, ∃ f, e ∈ sides f
  /-- An edge has two ends. -/
  card_ends : ∀ e, (ends e).card = 2
  /-- An even number of sides of a face end at a vertex. -/
  even_card : ∀ f v, Even {e ∈ sides f | v ∈ ends e}.card
  /-- An edge is a side of at most two faces. -/
  encard_le : ∀ e, {f | e ∈ sides f}.encard ≤ 2
  /-- Any two vertices are joined by edges. -/
  vertices_joined : ∀ v w, Relation.ReflTransGen (fun v w => ∃ e, v ∈ ends e ∧ w ∈ ends e) v w
  /-- Any two faces are joined across edges. -/
  faces_joined : ∀ f g, Relation.ReflTransGen (fun f g => ∃ e, e ∈ sides f ∧ e ∈ sides g) f g

/-- The **coboundary** modulo two: the linear map that takes a function `c` on the cells of one
dimension to the function whose value on a cell `f` of the next dimension is the sum of the values
of `c` on the sides of `f`.

See more: standard textbooks -/
def coboundaryModTwo (sides : F → Finset E) : (E → ZMod 2) →ₗ[ZMod 2] F → ZMod 2 :=
  LinearMap.pi fun f => ∑ e ∈ sides f, LinearMap.proj e

end Published3
