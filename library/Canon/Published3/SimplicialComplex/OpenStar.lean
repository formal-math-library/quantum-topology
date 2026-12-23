/-
The open star of a simplex.
-/
import Canon.Triangulation.Basic

/-!
# The open star of a simplex

The interior of a simplex is the simplex without its boundary.  The open star of a simplex `s` of a
simplicial complex is the union of the interiors of the simplices that have `s` as a face; it is an
open neighbourhood of the interior of `s` in the geometric realisation.

## Main definition

* `Published3.openStar K s`: the open star of `s`, as a subset of the realisation `|K|`.
-/

namespace Published3

variable {V : Type*} [Fintype V]

/-- The **open star** of a simplex `s` of the finite simplicial complex `K`: the union of the
interiors of the simplices `t` of `K` that have `s` as a face.  It is a subset of the geometric
realisation `|K|`, whose points are given by their barycentric coordinates.  The interior of the
simplex with the vertex set `t` consists of the points whose coordinates are positive at the
vertices of `t` and zero elsewhere.

See more: standard textbooks
See more: neumann-extended-bloch-group p.10 -/
def openStar (K : AbstractSimplicialComplex V) (s : Finset V) : Set K.stdRealization :=
  {x | ∃ t ∈ K.faces, s ⊆ t ∧ ∀ v, (v ∈ t → 0 < x.1 v) ∧ (v ∉ t → x.1 v = 0)}

end Published3
