import Mathlib.Data.Finsupp.Single
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The incoming functions of a cluster scattering diagram

A consistent scattering diagram is determined by its incoming walls. On the hyperplane `n^⊥` all of
its points near `p*(n)` lie on walls with the same product of functions. For the scattering diagram
of a seed this function is `1 + z ^ p*(n)` when `n` is a vector of the seed, and `1` otherwise.

## Main definition

* `Published3.Cluster.incomingSeries k n`: this function, as a power series in `z ^ p*(n)`.
-/

noncomputable section

namespace Published3.Cluster

open scoped Classical in
/-- The function of the incoming wall of a cluster scattering diagram in the hyperplane `n^⊥`, for
a primitive `n` in `N⁺`: it is `1 + X` if `n = e j` for an exchangeable index `j`, and `1`, so
that there is no wall, for the other `n`.  The variable `X` stands for the monomial of exponent
`p*(n)`.

See more: ghkk-canonical-bases-cluster p.28
See more: ghkk-canonical-bases-cluster p.27
Convention: the source gives the group element `Ψ(g)_n`; here it is recorded by its function, as for `Cluster.Wall`; an `n` that is not primitive has the value `1`. -/
def incomingSeries (k : Type*) [CommRing k] {ex : Type*} (n : ex →₀ ℕ) : PowerSeries k :=
  if ∃ j, n = Finsupp.single j 1 then 1 + PowerSeries.X else 1

end Published3.Cluster
