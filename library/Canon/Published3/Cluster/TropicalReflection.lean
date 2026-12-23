import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The piecewise-linear reflections of a bipartite diagram

The denominators of the cluster variables of a cluster algebra with a bipartite seed are vectors of
the root lattice.  Fomin and Zelevinsky follow them with two piecewise-linear involutions, one for
each part of the bipartition, which act on most vectors as products of simple reflections.

## Main definitions

* `Published3.Cluster.tropicalReflection`: the involutions `τ_+` and `τ_-`.
-/

namespace Published3.Cluster

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The **piecewise-linear involution** `τ_s` of the root lattice, for a Cartan matrix `A` whose
diagram is bipartite with the sign function `ε` and for a sign `s`.  A vector `γ` keeps its
coefficients at the vertices of the other sign, and at a vertex `i` with `ε i = s` the new one is
`-γ_i - ∑_{j ≠ i} a_ij max(γ_j, 0)`.

See more: hernandez-leclerc-cluster-algebras-quantum p.27
See more: fomin-zelevinsky-cluster-algebras-ii p.14
Convention: a vector is given by its coefficients on the simple roots; for every square integer matrix and sign function, an involution when `a_ij = 0` for any two vertices of the same sign. -/
def tropicalReflection (A : Matrix I I ℤ) (ε : I → ℤˣ) (s : ℤˣ) (γ : I → ℤ) : I → ℤ := fun i =>
  if ε i = s then -γ i - ∑ j ∈ Finset.univ.erase i, A i j * max (γ j) 0 else γ i

end Published3.Cluster
