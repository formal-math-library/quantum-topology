/-
Prime decompositions of oriented 3-manifolds and the numbers of their summands.
-/
import Canon.TopManifold.PrimeDecomposition

/-!
# Prime decompositions of 3-manifolds

A closed oriented 3-manifold, connected or not, is cut into prime manifolds: each of its components
is a connected sum of them.  By a theorem of Milnor the summands are unique up to order, so the
numbers below do not depend on the decomposition.

## Main definitions

* `Published3.Manifold3.PrimeDecomposition M`: a prime decomposition of the oriented
  3-manifold `M`.
* `PrimeDecomposition.divisor D P`: the number of the summands that are `P`.
* `PrimeDecomposition.circleSphereNumber D`: the number of the summands `S¹ × S²`.
-/

open Set Topology TopManifold

universe u

namespace Published3.Manifold3

/-- A **prime decomposition** of the oriented 3-manifold `M`: each connected component of `M`, with
the orientation of `M`, is the connected sum of a finite list of prime oriented 3-manifolds, none
of which is a 3-sphere.  A component that is a 3-sphere is the sum of the empty list.

See more: cfw-positivity-universal-pairing p.13; afw-3-manifold-groups p.7
Convention: manifolds are topological, which in dimension three is the same as smooth; the sources take `M` closed, and then its summands are closed. -/
structure PrimeDecomposition (M : OrientedManifold.{u} 3) where
  /-- The list of the summands of each component. -/
  summands : ConnectedComponents M.carrier → List (OrientedManifold.{u} 3)
  /-- The summands are prime manifolds other than the 3-sphere. -/
  isPrime : ∀ c, ∀ P ∈ summands c, IsPrime P ∧
    ¬ Nonempty (P.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  /-- Each component is the connected sum of its summands. -/
  isSum : ∀ c, ∃ (N : OrientedManifold.{u} 3) (f : N.carrier → M.carrier),
    IsOpenEmbedding f ∧ range f = ConnectedComponents.mk ⁻¹' {c} ∧
      N.orientation.PreservesOn M.orientation f univ ∧ IsIteratedConnectedSum (summands c) N

namespace PrimeDecomposition

variable {M : OrientedManifold.{u} 3}

open scoped Classical in
/-- The **divisor** `Σ(M)` of the prime decomposition `D` of `M`.  Its value at the oriented
3-manifold `P` is the multiplicity of `P`: the number of the summands, over all components of `M`,
that are homeomorphic to `P` by a homeomorphism that preserves the orientations.

See more: cfw-positivity-universal-pairing p.18
Convention: the source takes `M` closed and `P` prime and irreducible; at `S¹ × S²` the value is `s(M)`, at the 3-sphere and at manifolds that are not prime it is zero, and so it is if infinitely many components of `M` have a summand `P`. -/
noncomputable def divisor (D : PrimeDecomposition M) (P : OrientedManifold.{u} 3) : ℕ :=
  ∑ᶠ c, (D.summands c).countP fun Q => Q.Homeomorphic P

open scoped Classical in
/-- The number `s(M)` of the summands, over all components of `M`, of the prime decomposition `D`
of `M` that are products `S¹ × S²` of a circle and a 2-sphere.

See more: cfw-positivity-universal-pairing p.13
Convention: the source takes `M` closed; the number is zero if infinitely many components of `M` have such a summand. -/
noncomputable def circleSphereNumber (D : PrimeDecomposition M) : ℕ :=
  ∑ᶠ c, (D.summands c).countP fun Q =>
    Nonempty (Q.carrier ≃ₜ Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

end PrimeDecomposition

end Published3.Manifold3
