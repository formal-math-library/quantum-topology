import Canon.Published2.PureComplex
import Mathlib.Data.Set.Card

/-!
# Pseudomanifolds with boundary

In a pseudomanifold with boundary each ridge lies in at most two facets. The ridges that lie in one
facet only form the boundary.

## Main definitions

* `Published2.Pseudomanifold.IsPseudomanifoldWithBoundary K n`: pseudomanifolds of dimension `n`
  with boundary.
-/

namespace Published2.Pseudomanifold

/-- A complex is a **pseudomanifold with boundary**, of dimension `n`, when it is pure of dimension
`n` and each of its ridges lies in at most two facets.

See more: fomin-shapiro-thurston-triangulated-surfaces p.10
Convention: the boundary may be empty, and the complex may be infinite or have no face; for `n = 0` it has at most two points, which are the facets at the empty set. -/
structure IsPseudomanifoldWithBoundary {V : Type*} (K : PreAbstractSimplicialComplex V) (n : ℕ) :
    Prop where
  /-- Every face lies in a face of dimension `n`. -/
  isPure : PureComplex.IsPure K n
  /-- Every ridge lies in at most two facets. -/
  encard_facets_le : ∀ r ∈ PureComplex.ridges K n,
    {s ∈ PureComplex.facets K n | r ⊆ s}.encard ≤ 2

end Published2.Pseudomanifold
