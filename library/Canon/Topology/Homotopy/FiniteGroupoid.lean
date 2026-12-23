import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Finite `n`-groupoids

An `n`-groupoid is a homotopy `n`-type: a topological space whose homotopy groups vanish in the
degrees above `n`, at every base point.  It is finite when it has finitely many path components
and all of its homotopy groups are finite.

## Main definitions

* `Topology.IsFiniteGroupoid n X`: the space `X` is a finite `n`-groupoid.
-/

namespace Topology

/-- A topological space `X` is a **finite `n`-groupoid** when it is an `n`-groupoid, that is, a
homotopy `n`-type, the homotopy groups `π_k(X, x)` being trivial for every `k > n` and every
base point `x`, and moreover the set `π_0(X)` of its path components is finite and the homotopy
groups `π_k(X, x)` with `k ≥ 1` are finite for every base point `x`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.33
See more: douglas-reutter-fusion-2-categories-4-manifolds p.33 -/
structure IsFiniteGroupoid (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop where
  /-- the homotopy groups in the degrees above `n` are trivial, at every base point -/
  subsingleton_homotopyGroup (k : ℕ) (x : X) : n < k → Subsingleton (π_ k X x)
  /-- the set of path components is finite -/
  finite_zerothHomotopy : Finite (ZerothHomotopy X)
  /-- the homotopy groups in positive degrees are finite, at every base point -/
  finite_homotopyGroup (k : ℕ) (x : X) : 0 < k → Finite (π_ k X x)

end Topology
