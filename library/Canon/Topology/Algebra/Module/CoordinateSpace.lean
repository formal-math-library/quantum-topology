/-
The coordinate space `ℝ^A` over an arbitrary index set, as a topological vector space.
-/
import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The coordinate space `ℝ^A`

For an index type `A`, of any cardinality, the functions `A → ℝ` form a real vector space under
the pointwise operations, and a topological space under the product topology; the two structures
make it a topological vector space.

## Main definitions

* `realCoordinateSpace A`: the space `ℝ^A`, as an object of `TopModuleCat ℝ`.

The `a`-th coordinate of a point `x` is the value `x a`, and the `a`-th coordinate of a map `f`
into `ℝ^A` is `fun y => f y a`. A subset of `ℝ^A` has the subspace topology of Mathlib's subtypes.
-/

universe u

/-- The coordinate space `ℝ^A` of an index type `A`: the type of all functions `A → ℝ`, as a
topological real vector space. Its operations are the pointwise ones and its topology is the
product topology of the copies of `ℝ` indexed by `A`; both are Mathlib's structures on the
functions `A → ℝ`.

See more: standard textbooks -/
def realCoordinateSpace (A : Type u) : TopModuleCat.{u} ℝ :=
  TopModuleCat.of ℝ (A → ℝ)
