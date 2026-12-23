/-
Existence of prime decompositions of compact oriented three-manifolds.
-/
import Canon.Bridge.Proofs.KneserMilnor.Core
import Canon.Bridge.Proofs.KneserMilnor.Existence
import Canon.TopManifold.PrimeDecomposition.Statements

/-!
# Kneser's existence theorem

A list of summands other than the sphere gives as many non-planar parts, and these are bounded, so
a longest list exists; its members are prime.
-/

universe u

namespace TopManifold

/-- A compact connected oriented 3-manifold other than the sphere is an iterated connected sum of
prime manifolds other than the sphere.

Route: Kneser's proof, as Milnor and Hempel give it.  The results it cites are these.
(1) Moise's theorem, that three-manifolds are triangulated.  In its place the manifold is the
compact side of a smooth manifold without boundary (`KneserMilnor.exists_compactSideModel`),
covered there by a mesh of tetrahedra (`Canon.exists_isMesh`).
(2) Kneser's bound on the number of spheres, here on the non-planar parts between them:
`KneserMilnor.exists_bound_nonplanarParts`.  Systems of spheres are cut along discs and pushed
across returning arcs until their traces are normal, which keeps the pieces that are neither planar
nor doubly covered (`KneserMilnor.exists_bound_goodPieces_of`); systems in normal position have
boundedly many such pieces (`KneserMilnor.exists_bound_goodPieces`).
(3) Alexander's theorem, that a sphere in the three-sphere bounds balls.  In its place the
topological Schoenflies theorem shows that a summand is the sphere when it is planar outside a ball
(`KneserMilnor.nonempty_homeomorph_sphere_of_isPlanar`).
(4) Connected sums are associative: `KneserMilnor.exists_isConnectedSum_assoc`.  So a longest list
of summands consists of primes (`KneserMilnor.exists_prime_decomposition`). -/
theorem exists_isIteratedConnectedSum_isPrime_proved (M : OrientedManifold.{u} 3)
    [CompactSpace M.carrier] [ConnectedSpace M.carrier]
    (hM : ¬ Nonempty (M.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ L : List (OrientedManifold.{u} 3), L ≠ [] ∧
      (∀ P ∈ L, CompactSpace P.carrier ∧ ConnectedSpace P.carrier ∧
        ¬ Nonempty (P.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧ IsPrime P) ∧
      IsIteratedConnectedSum L M :=
  KneserMilnor.exists_prime_decomposition M hM
    (KneserMilnor.exists_bound_nonplanarParts M.carrier M.isTopologicalManifold)

end TopManifold
