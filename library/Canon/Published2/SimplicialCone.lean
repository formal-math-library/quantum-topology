import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Real.Basic

/-!
# The cone over the realisation of an abstract simplicial complex

The standard realisation of an abstract simplicial complex lies in the space of finitely supported
functions on the vertices, in the hyperplane where the coordinates sum to one. The half-lines from
the origin through its points fill a cone, with one simplicial cone for each simplex.
-/

namespace Published2.SimplicialCone

variable {V : Type*}

/-- The **cone** over the standard realisation of an abstract simplicial complex `K`: the vectors
with non-negative coordinates whose support is a simplex of `K` or empty. The simplex with vertex
set `s` contributes the simplicial cone spanned by the basis vectors of `s`.

See more: standard textbooks
Convention: the cone is closed at the apex, so the zero vector belongs to it, also if `K` has no simplex; the coordinates are finitely supported functions on the vertices, so that infinite complexes are allowed. -/
def cone (K : PreAbstractSimplicialComplex V) : Set (V →₀ ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ x.support ∈ insert ∅ K.faces}

end Published2.SimplicialCone
