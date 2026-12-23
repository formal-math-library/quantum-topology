/-
The prime decomposition theorem of Kneser and Milnor for compact oriented 3-manifolds.
-/
import Canon.Manifold3.Irreducible
import Canon.TopManifold.PrimeDecomposition

/-!
# Prime decomposition of 3-manifolds

* `TopManifold.exists_isIteratedConnectedSum_isPrime`: existence of the decomposition (Kneser).
* `TopManifold.isIteratedConnectedSum_unique`: its uniqueness (Milnor), with the independence of
  a connected sum from the choices made.
* `TopManifold.isIrreducible_or_homeomorph_circle_prod_sphere_of_isPrime`: prime manifolds are
  irreducible or are products of a circle and a sphere.
-/

universe u

namespace TopManifold

/-- **Existence of prime decompositions** (Kneser).  Let `M` be a compact connected oriented
3-manifold, possibly with boundary, that is not homeomorphic to the 3-sphere.  Then some nonempty
list of compact connected oriented prime manifolds, none of them a 3-sphere, has `M` as iterated
connected sum.  As every orientation of `M` is allowed, this covers every orientable `M`.

Catalogue: qt-thm-w-kneser-s-existence-theorem-for-prime-decompositi
Convention: an orientable manifold is taken with one, arbitrary, of its orientations; balls are tame.
First proved or stated (we believe): Kneser (1929), Geschlossene Flächen in dreidimensionalen Mannigfaltigkeiten. -/
theorem exists_isIteratedConnectedSum_isPrime (M : OrientedManifold.{u} 3)
    [CompactSpace M.carrier] [ConnectedSpace M.carrier]
    (hM : ¬ Nonempty (M.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ L : List (OrientedManifold.{u} 3), L ≠ [] ∧
      (∀ P ∈ L, CompactSpace P.carrier ∧ ConnectedSpace P.carrier ∧
        ¬ Nonempty (P.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧ IsPrime P) ∧
      IsIteratedConnectedSum L M := sorry

/-- **Uniqueness of prime decompositions** (Milnor).  The oriented connected sum of two compact
connected oriented 3-manifolds does not depend on the balls and the gluing map: any two sums are
homeomorphic by a homeomorphism preserving orientation.  Moreover, let `M` be a compact connected
oriented 3-manifold, not homeomorphic to the 3-sphere and with no 2-sphere among the components of
its boundary.  Suppose that `M` is an iterated connected sum of each of two nonempty lists of
compact connected oriented manifolds which are prime, are not 3-spheres and have no 2-sphere among
the components of their boundaries.  Then the lists have equal length and, after a permutation,
corresponding members are homeomorphic by homeomorphisms preserving orientation.

Catalogue: qt-thm-w-milnor-s-uniqueness-of-the-prime-decomposition-o
Convention: maps are homeomorphisms, in dimension three the same as diffeomorphisms up to isotopy; the 3-sphere is not counted as a prime summand.
First proved or stated (we believe): Milnor (1962), A unique decomposition theorem for 3-manifolds. -/
theorem isIteratedConnectedSum_unique :
    (∀ A B P P' : OrientedManifold.{u} 3, CompactSpace A.carrier → ConnectedSpace A.carrier →
      CompactSpace B.carrier → ConnectedSpace B.carrier →
      IsConnectedSum A B P → IsConnectedSum A B P' → P.Homeomorphic P') ∧
    ∀ (M : OrientedManifold.{u} 3) [CompactSpace M.carrier] [ConnectedSpace M.carrier],
      ¬ Nonempty (M.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      (∀ x ∈ boundary 3 M.carrier, ¬ Nonempty (↥(connectedComponentIn (boundary 3 M.carrier) x)
        ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
      ∀ L L' : List (OrientedManifold.{u} 3), L ≠ [] → L' ≠ [] →
      (∀ P ∈ L ++ L', CompactSpace P.carrier ∧ ConnectedSpace P.carrier ∧
        ¬ Nonempty (P.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧ IsPrime P ∧
        ∀ x ∈ boundary 3 P.carrier, ¬ Nonempty (↥(connectedComponentIn (boundary 3 P.carrier) x)
          ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
      IsIteratedConnectedSum L M → IsIteratedConnectedSum L' M →
      ∃ σ : Fin L.length ≃ Fin L'.length, ∀ i, (L.get i).Homeomorphic (L'.get (σ i)) := sorry

/-- **Prime orientable 3-manifolds are irreducible or `S¹ × S²`.**  A prime compact connected
oriented 3-manifold, possibly with boundary, is irreducible or is homeomorphic to the product of
a circle and a 2-sphere.

Catalogue: qt-thm-w-prime-orientable-3-manifolds-are-irreducible-or
Convention: manifolds, spheres and homeomorphisms are topological, spheres and balls being tame; by Moise this is in dimension three the same as the smooth category.
First proved or stated (we believe): Milnor (1962), A unique decomposition theorem for 3-manifolds. -/
theorem isIrreducible_or_homeomorph_circle_prod_sphere_of_isPrime (N : OrientedManifold.{u} 3)
    [CompactSpace N.carrier] [ConnectedSpace N.carrier] (hN : IsPrime N) :
    Manifold3.IsIrreducible N.carrier ∨
      Nonempty (N.carrier ≃ₜ Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := sorry

end TopManifold
