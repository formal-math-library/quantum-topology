/-
Prime manifolds and iterated connected sums.
-/
import Canon.TopManifold.ConnectedSum

/-!
# Prime manifolds and iterated connected sums

## Main definitions

* `TopManifold.IsPrime P`: the oriented manifold `P` is not a nontrivial connected sum.
* `TopManifold.IsIteratedConnectedSum L P`: `P` is a connected sum of the manifolds of the
  list `L`.
-/

universe u

namespace TopManifold

/-- The oriented manifold `P` of dimension `n` is **prime**: it is connected and cannot be
written as a nontrivial connected sum, that is, whenever `P` is a connected sum of two connected
oriented manifolds, one of the two summands is homeomorphic to the sphere of dimension `n`.

See more: afw-3-manifold-groups p.7
Convention: manifolds and summands are connected, as all manifolds of the source are; the sphere itself is not excluded, and a statement about primes other than the sphere says so; for compact `P` the summands are compact. -/
def IsPrime {n : ℕ} (P : OrientedManifold.{u} n) : Prop :=
  ConnectedSpace P.carrier ∧
  ∀ A B : OrientedManifold.{u} n, ConnectedSpace A.carrier → ConnectedSpace B.carrier →
    IsConnectedSum A B P →
      Nonempty (A.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∨
        Nonempty (B.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- The oriented manifold `P` is an **iterated connected sum** `N₁ # ⋯ # N_r` of the manifolds of
the list `[N₁, …, N_r]`:

* for the empty list, `P` is homeomorphic to the sphere;
* for a list with one entry `N`, there is an orientation-preserving homeomorphism from `N`
  onto `P`;
* for a longer list `N :: L`, `P` is a connected sum of `N` and of some manifold which is an
  iterated connected sum of `L`.

See more: afw-3-manifold-groups p.7
Convention: the sum is bracketed from the right, with balls and gluing maps left free at every step; the sum of no manifolds is the sphere. -/
def IsIteratedConnectedSum {n : ℕ} :
    List (OrientedManifold.{u} n) → OrientedManifold.{u} n → Prop
  | [], P => Nonempty (P.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  | [N], P => N.Homeomorphic P
  | N :: N' :: L, P => ∃ K, IsIteratedConnectedSum (N' :: L) K ∧ IsConnectedSum N K P

end TopManifold
