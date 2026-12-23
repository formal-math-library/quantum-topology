/-
Closed cells of an arrangement of affine functions, their vertices, unions of closed cells, and
chains of cells.
-/
import Canon.Published2.Arrangement.SignVector
import Mathlib.Order.Preorder.Chain

/-!
# The cells of an arrangement

Affine functions on a real vector space cut it into cells, the sets of points with the same sign
vector.  The closed cells are convex polyhedra, and a union of closed cells is a subcomplex of the
decomposition.

## Main definitions

* `Published2.Arrangement.closedCell f x`: the closed cell with the point `x` in its interior.
* `Published2.Arrangement.vertices f x`: the vertices of that closed cell.
* `Published2.Arrangement.IsSubcomplex f U`: the set `U` is a union of closed cells.
* `Published2.Arrangement.IsCellChain f U c s`: the points of `s` are the points that `c` chooses in
  the cells of a chain in `U`.
-/

namespace Published2.Arrangement

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The *closed cell* of the point `x`: all points whose sign vector is a face of the sign vector of
`x`.  It is the polyhedron of the points at which no function `f i` is positive unless it is so at
`x`, and none is negative unless it is so at `x`.

See more: standard textbooks -/
def closedCell (f : ι → E →ᵃ[ℝ] ℝ) (x : E) : Set E :=
  {y | IsFace (signVector f y) (signVector f x)}

/-- The *vertices* of the closed cell of the point `x`: its faces of dimension zero, which are the
cells in it that consist of a single point.

See more: standard textbooks -/
def vertices (f : ι → E →ᵃ[ℝ] ℝ) (x : E) : Set E :=
  {v ∈ closedCell f x | {y | signVector f y = signVector f v} = {v}}

/-- The set `U` is a *subcomplex* of the cell decomposition by the functions `f i`, that is, a union
of closed cells: together with a point it contains the closed cell of that point.

See more: standard textbooks -/
def IsSubcomplex (f : ι → E →ᵃ[ℝ] ℝ) (U : Set E) : Prop :=
  ∀ x ∈ U, closedCell f x ⊆ U

/-- The finite set `s` represents a *chain of cells* in `U`, where `c` chooses a point in every
cell, given by its sign vector: each point of `s` is the chosen point of a cell that meets `U`, and
of the cells of any two points of `s` one is a face of the other.  So `s` is the set of vertices of
a simplex of the derived subdivision, in which each chain of cells spans a simplex.

See more: standard textbooks
See more: paris-braid-groups-artin p.32
Convention: affine functions in place of linear ones, and only the cells that meet `U`; the empty set belongs to the empty chain; `c` has to choose its points in their cells, as the cell of a chosen point is read off from the point. -/
def IsCellChain (f : ι → E →ᵃ[ℝ] ℝ) (U : Set E) (c : (ι → SignType) → E) (s : Finset E) : Prop :=
  (∀ p ∈ s, ∃ x ∈ U, c (signVector f x) = p) ∧
    IsChain (fun p q => IsFace (signVector f p) (signVector f q)) (s : Set E)

end Published2.Arrangement
