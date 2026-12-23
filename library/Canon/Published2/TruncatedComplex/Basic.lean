/-
Simplicial complexes truncated at some of their vertices.
-/
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Truncated simplicial complexes

In an ideal triangulation of a 3-manifold some or all vertices are ideal.  They are cut off,
together with the corners of the tetrahedra at them, and the triangles left by the cuts make up the
boundary of the manifold.  Here the triangulation is a simplicial complex, of any dimension, and the
truncated complex is a subset of its polyhedron.

## Main definitions

* `Published2.TruncatedComplex.truncation K I`: the polyhedron of `K` truncated at the vertices `I`.
* `Published2.TruncatedComplex.truncationFaces K I`: the part of it where the cuts were made.
-/

namespace Published2.TruncatedComplex

variable {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V) (I : Set V)

/-- The polyhedron of the simplicial complex `K` **truncated** at the vertices in `I`: the points
whose barycentric coordinate at every vertex in `I` is at most `2 / 3`.

See more: detcherry-kalfagianni-gromov-norm p.7
See more: detcherry-kalfagianni-gromov-norm p.7
See more: detcherry-kalfagianni-gromov-norm p.8
Convention: the simplices are cut where the coordinate at an ideal vertex is `2 / 3`, so that the cuts at different vertices do not meet; the complex can have any dimension. -/
def truncation : Set (V →₀ ℝ) :=
  {x ∈ K.realization.space | ∀ v ∈ I, x v ≤ 2 / 3}

/-- The **truncation faces** of the polyhedron of `K` truncated at the vertices in `I`: the points
where one of these vertices was cut off, whose barycentric coordinate there is `2 / 3`.

See more: detcherry-kalfagianni-gromov-norm p.7
See more: detcherry-kalfagianni-gromov-norm p.7
See more: detcherry-kalfagianni-gromov-norm p.8 -/
def truncationFaces : Set (V →₀ ℝ) :=
  {x ∈ K.realization.space | ∃ v ∈ I, x v = 2 / 3}

end Published2.TruncatedComplex
