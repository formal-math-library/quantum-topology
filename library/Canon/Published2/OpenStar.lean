import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.Real.Basic

/-!
# Open stars

The open star of a simplex of a simplicial complex consists of the interiors of all simplices that
have it as a face.

## Main definitions

* `Published2.OpenStar.simplexInterior t`: the interior of a simplex.
* `Published2.OpenStar.starFaces K s`: the simplices that have `s` as a face.
* `Published2.OpenStar.openStar K s`: the open star of `s`.
-/

namespace Published2.OpenStar

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The interior of the simplex with the vertices `t`: its points that lie in no proper face.

See more: standard textbooks
Convention: a simplex is given by its finite set of vertices, which are affinely independent; the interior of a vertex is this point. -/
def simplexInterior (t : Finset E) : Set E :=
  convexHull ℝ (t : Set E) \ ⋃ u ∈ {u : Finset E | u ⊂ t}, convexHull ℝ (u : Set E)

variable (K : Geometry.SimplicialComplex ℝ E) (s : Finset E)

/-- The simplices of the complex `K` that have `s` as a face.

See more: standard textbooks -/
def starFaces : Set (Finset E) :=
  {t ∈ K.faces | s ⊆ t}

/-- The open star of a simplex `s` of the complex `K`: the union of the interiors of the simplices
that have `s` as a face.

See more: standard textbooks -/
def openStar : Set E :=
  ⋃ t ∈ starFaces K s, simplexInterior t

end Published2.OpenStar
