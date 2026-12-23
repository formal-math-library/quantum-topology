/-
The facets and the boundary of a permutohedron.
-/
import Canon.StatementNotions.Permutohedron

/-!
# The boundary of a permutohedron

The permutohedron on a finite set `S` of coordinates is cut out of its affine space by half-spaces,
one for every non-empty proper subset `T` of `S`.  Each of them gives a facet, and the facets make
up the boundary.

## Main definitions

* `Published3.permutohedronFacet S T`: the facet of the subset `T`.
* `Published3.permutohedronBoundary S`: the union of the facets.
-/

open StatementNotions

namespace Published3

variable {ι : Type*}

/-- The **facet** `F_T` of the permutohedron on `S` that belongs to a non-empty proper subset `T` of
`S`: the points whose coordinates in `T` have the least possible sum `1 + 2 + ⋯ + |T|`.

See more: lawson-lipshitz-sarkar-burnside p.12
Convention: the formula is kept for every `T`; for `T = ∅` and for `T = S` it gives the whole permutohedron, which is not a facet. -/
def permutohedronFacet (S T : Finset ι) : Set (ι → ℝ) :=
  {x ∈ permutohedron S | ∑ i ∈ T, x i = T.card * (T.card + 1) / 2}

/-- The **boundary** of the permutohedron on `S`: the union of its facets, one for every non-empty
proper subset `T` of `S`.

See more: lawson-lipshitz-sarkar-burnside p.12 -/
def permutohedronBoundary (S : Finset ι) : Set (ι → ℝ) :=
  ⋃ (T : Finset ι) (_ : T.Nonempty ∧ T ⊂ S), permutohedronFacet S T

end Published3
