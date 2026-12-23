import Canon.Published2.PureComplex
import Canon.SimplicialComplex.StarLink
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

/-!
# Pseudomanifolds and strongly connected complexes

Two facets of a pure simplicial complex are neighbours when they share a ridge. This makes the
facets the nodes of a graph, the dual graph. A complex is a pseudomanifold when every ridge lies in
exactly two facets.

## Main definitions

* `Published2.Pseudomanifold.dualGraph K n`: the dual graph of a complex of dimension `n`.
* `Published2.Pseudomanifold.IsStronglyConnected K n`: the dual graph is connected.
* `Published2.Pseudomanifold.IsLocallyStronglyConnected K n`: the star of every face is strongly
  connected.
* `Published2.Pseudomanifold.IsPseudomanifold K n`: pseudomanifolds of dimension `n`, without
  boundary.
-/

namespace Published2.Pseudomanifold

variable {V : Type*} (K : PreAbstractSimplicialComplex V) (n : ℕ)

/-- The dual graph of a pure complex of dimension `n`: its nodes are the facets, and two different
facets are neighbours when they have a common ridge.

See more: izmestiev-joswig-branched-coverings-triangulations p.4
See more: fomin-shapiro-thurston-triangulated-surfaces p.10
Convention: in a complex of points, `n = 0`, the ridge is the empty set and any two points are neighbours. -/
def dualGraph : SimpleGraph (PureComplex.facets K n) where
  Adj s t := s ≠ t ∧ ∃ r ∈ PureComplex.ridges K n, r ⊆ s ∧ r ⊆ t
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hr => ⟨hr.1, hr.2.2, hr.2.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A pure complex of dimension `n` is strongly connected when its dual graph is connected: it has a
facet, and any two facets are joined by a path of facets in which consecutive ones share a ridge.

See more: izmestiev-joswig-branched-coverings-triangulations p.5 -/
def IsStronglyConnected : Prop :=
  (dualGraph K n).Connected

/-- A pure complex of dimension `n` is locally strongly connected when the star of each of its faces
is strongly connected.

See more: izmestiev-joswig-branched-coverings-triangulations p.12 -/
def IsLocallyStronglyConnected : Prop :=
  ∀ s : K.faces, IsStronglyConnected (K.simplexStar s) n

/-- A **pseudomanifold** of dimension `n`: a complex, pure of dimension `n`, in which each ridge
lies in exactly two facets.

See more: fomin-shapiro-thurston-triangulated-surfaces p.26
See more: izmestiev-joswig-branched-coverings-triangulations p.9
Convention: the complex need not be locally finite, as it is throughout in the work of Izmestiev and Joswig; it may have no face; for `n = 0` it consists of two points, which are the facets at the empty set. -/
structure IsPseudomanifold : Prop where
  /-- Every face lies in a face of dimension `n`. -/
  isPure : PureComplex.IsPure K n
  /-- Every ridge lies in exactly two facets. -/
  ncard_facets : ∀ r ∈ PureComplex.ridges K n, {s ∈ PureComplex.facets K n | r ⊆ s}.ncard = 2

end Published2.Pseudomanifold
