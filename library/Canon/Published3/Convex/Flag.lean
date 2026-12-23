/-
Faces and flags of convex polyhedra.
-/
import Canon.Published2.OrderComplex
import Mathlib.Analysis.Convex.Exposed
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Faces and flags of convex polyhedra

A face of a convex polyhedron is the set of its points at which a linear functional has its largest
value on the polyhedron.  A flag is a chain of proper faces, one of each dimension.  All chains of
proper faces are the simplices of the barycentric subdivision of the boundary.

## Main definitions

* `Published3.IsFace P k F`: the set `F` is a face of dimension `k` of `P`.
* `Published3.IsFlag P F`: the faces `F 0 ⊆ F 1 ⊆ ⋯` are a flag of `P`.
* `Published3.boundarySubdivision P`: the barycentric subdivision of the boundary of `P`.
-/

namespace Published3

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The set `F` is a **face of dimension `k`** of the convex polyhedron `P`: it is not empty, it is
the set of the points of `P` at which some continuous linear functional takes its largest value on
`P`, and `k` is the dimension of the least affine subspace that contains it. The faces of dimension
`0` are the vertices, each as a set with one element, those of dimension `1` the edges, and the
facets have one dimension less than `P`. The polyhedron `P` is one of its own faces.

See more: brady-mccammond-braids-posets-orthoschemes p.4
Convention: `P` can be any set in a real topological vector space, bounded or not. The empty set, which the source also counts as a face, has no dimension in `ℕ` and is left out. -/
def IsFace (P : Set E) (k : ℕ) (F : Set E) : Prop :=
  F.Nonempty ∧ IsExposed ℝ P F ∧ Module.rank ℝ (vectorSpan ℝ F) = k

/-- The sets `F 0, …, F (n - 1)` are a **flag** of the polyhedron `P`: the dimension of `P` is `n`,
the sets are faces of `P` of the dimensions `0, …, n - 1`, and each is contained in the next. So a
flag has one proper face of every dimension. A flag of a polyhedron of dimension `3` is a vertex, an
edge that ends there and a facet that contains this edge.

See more: standard textbooks -/
def IsFlag (P : Set E) {n : ℕ} (F : Fin n → Set E) : Prop :=
  IsFace P n P ∧ (∀ i : Fin n, IsFace P i (F i)) ∧ Monotone F

/-- The **barycentric subdivision** of the boundary of the polyhedron `P`, as an abstract simplicial
complex: the order complex of the proper faces of `P`. Its vertices are the proper faces, each of
which stands for its centre, and a nonempty finite set of them is a simplex when it is a chain for
inclusion. The simplices of the largest dimension are the flags of `P`.

See more: brady-mccammond-braids-posets-orthoschemes p.5 -/
def boundarySubdivision (P : Set E) :
    AbstractSimplicialComplex {F : Set E // F ≠ P ∧ ∃ k : ℕ, IsFace P k F} :=
  Published2.OrderComplex.orderComplex _

end Published3
