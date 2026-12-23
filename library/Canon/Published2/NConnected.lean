/-
Spaces that are n-connected.
-/
import Canon.Topology.Homotopy.NConnected

/-!
# Spaces that are `n`-connected

A space is `n`-connected if its homotopy groups are trivial up to degree `n`.

## Main definition

* `Published2.NConnected.IsNConnectedSpace n X`: the space `X` is `n`-connected.
-/

namespace Published2.NConnected

/-- A topological space `X` is **`n`-connected** if `π_k(X)` is trivial for all `k ≤ n`.  Here
`π_0(X)` is the set of path components, so that 0-connected means path connected and 1-connected
means simply connected.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.174.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Definition 49.3; Lurie, Higher Topos
Theory, arXiv:math/0608040
Convention: the space has a point, so the empty space is not `n`-connected; the groups are taken at one base point, and as `X` is path connected every base point gives the same condition. -/
def IsNConnectedSpace (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  IsNConnected n X

end Published2.NConnected
