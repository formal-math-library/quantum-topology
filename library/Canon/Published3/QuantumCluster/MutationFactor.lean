import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Defs

/-!
# The factors of the quantum mutation of cluster X-coordinates

The quantum mutation of Fock and Goncharov in the direction `k` multiplies the coordinate `X i`,
for `i ≠ k`, by a factor in the one variable `X k`.  This file defines that factor, and the finite
product of which it is made.

## Main definitions

* `Published3.QuantumCluster.mutationProduct q X a`: the product
  `(1 + q X) (1 + q ^ 3 X) ⋯ (1 + q ^ (2 a - 1) X)`.
* `Published3.QuantumCluster.mutationFactor q X n`: the factor for the entry `n` of the exchange
  matrix.
-/

namespace Published3.QuantumCluster

variable {R : Type*} [CommSemiring R]

/-- The product `G_a(q; X) = (1 + q X) (1 + q ^ 3 X) ⋯ (1 + q ^ (2 a - 1) X)` of `a` factors, for an
element `X` of an algebra and a scalar `q`.  It is `1` for `a = 0`.

See more: fock-goncharov-cluster-ensembles p.35 -/
def mutationProduct {A : Type*} [Semiring A] [Algebra R A] (q : R) (X : A) (a : ℕ) : A :=
  ((List.range a).map fun i => 1 + q ^ (2 * i + 1) • X).prod

/-- The factor by which the quantum mutation in the direction `k` multiplies the cluster
coordinate `X i`, `i ≠ k`: here `X` is the coordinate `X k`, `n` is the entry `ε i k` of the
exchange matrix and `q` is the parameter `q_k` of the direction.  The factor is
`G_|n|(q; X)` for `n ≤ 0` and `G_|n|(q; X⁻¹)⁻¹` for `n ≥ 0`, where `G` is
`Published3.QuantumCluster.mutationProduct`; both are `1` for `n = 0`.

See more: fock-goncharov-cluster-ensembles p.35 -/
def mutationFactor {F : Type*} [DivisionRing F] [Algebra R F] (q : R) (X : F) (n : ℤ) : F :=
  if n ≤ 0 then mutationProduct q X n.natAbs else (mutationProduct q X⁻¹ n.natAbs)⁻¹

end Published3.QuantumCluster
