import Canon.Published2.Pseudomanifold.Boundary
import Canon.SimplicialComplex.SingularManifold

/-!
# Properly embedded curves in a triangulated surface

A curve in the 1-skeleton of a triangulated surface, an arc or a simple closed curve, is properly
embedded when it meets the boundary of the surface in its end points only.

## Main definitions

* `Published2.SimplicialCurve.IsProperlyEmbedded K C`: the subcomplex `C` of the triangulated
  surface `K` is a properly embedded arc or simple closed curve.
-/

namespace Published2.SimplicialCurve

variable {V : Type*}

open Classical in
/-- The subcomplex `C` of a triangulated surface `K` is a **properly embedded curve**: it is a
connected one-dimensional manifold, that is an arc or a simple closed curve, and it meets the
boundary of `K` exactly in its own boundary. So the ends of an arc lie on the boundary of the
surface, and no other vertex and no edge of the curve does.

Convention: the surface is given by its simplicial complex, and the condition is written for any complex `K`; connected means that any two vertices of `C` are joined by a path of edges of `C`.

See more: standard textbooks -/
structure IsProperlyEmbedded (K C : PreAbstractSimplicialComplex V) : Prop where
  /-- The curve is a subcomplex of the surface. -/
  le : C ≤ K
  /-- The curve has finitely many vertices and edges. -/
  finite : C.faces.Finite
  /-- The curve has a vertex. -/
  nonempty : C.vertices.Nonempty
  /-- Any two vertices of the curve are joined by a path of edges. -/
  connected : ∀ v ∈ C.vertices, ∀ w ∈ C.vertices,
    Relation.ReflTransGen (fun x y => ∃ e ∈ C, x ∈ e ∧ y ∈ e) v w
  /-- The curve is a manifold of dimension one: the link of each vertex consists of two vertices,
  or of a single one if the vertex is an end. -/
  link_eq : ∀ v ∈ C.vertices, ∃ a b, (C.link {v}).faces = {{a}, {b}}
  /-- The curve meets the boundary of the surface in its own boundary. -/
  inf_boundary : C ⊓ Pseudomanifold.boundary K 2 = Pseudomanifold.boundary C 1

end Published2.SimplicialCurve
