/-
The tautological knot invariant and its extension to singular knots.
-/
import Canon.Vassiliev.SkeinExtension
import Canon.Topology.Knot.ConnectedSum
import Canon.Lemmas.Knot.ParametrizedBridge

/-!
# The tautological knot invariant

The algebra of knots `ℤ𝒦` (`KnotAlgebra`) has the isotopy classes of knots as a basis over the
integers, and its product is the connected sum. The tautological knot invariant sends a knot to
its own class, an element of this basis. Like every knot invariant with values in an abelian
group it extends to singular knots by the Vassiliev skein relation, and the value at a singular
knot with `k` double points is an alternating sum of `2 ^ k` knots.

## Main definitions

* `Vassiliev.tautological K`: the value at the singular knot `K` of the tautological knot
  invariant extended to singular knots.
-/

open scoped Manifold

namespace Vassiliev

open Knot

/-- The tautological knot invariant, extended to singular knots, at a singular knot `K` with `k`
double points in `ℝ³`. The tautological invariant sends a knot to its own isotopy class,
regarded as an element of the basis of the algebra of knots `ℤ𝒦` (`KnotAlgebra.of`), the monoid
algebra over the integers of the knots under the connected sum. It is extended to singular knots
by the Vassiliev skein relation (`Vassiliev.skeinExtension`), the value at a singular knot with
a chosen double point being the value at the singular knot with a positive crossing there minus
the value at the one with a negative crossing. So the value at `K` is the alternating sum in
`ℤ𝒦` of the `2 ^ k` knots obtained by resolving all double points of `K`, a knot with `m`
negative crossings in place of double points taken with the sign `(-1) ^ m`. For `k = 0` the
singular knot `K` is a knot and the value is its class.

See more: cdm-vassiliev-book p.74
See more: cdm-vassiliev-book p.74
Convention: the marking of `K` only indexes the sum, the value depends on the singular knot alone. -/
noncomputable def tautological {k : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    KnotAlgebra :=
  skeinExtension
    (Quot.lift (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
      KnotAlgebra.of L.knotType) fun _ _ h => congrArg KnotAlgebra.of h.knotType_eq) K

end Vassiliev
