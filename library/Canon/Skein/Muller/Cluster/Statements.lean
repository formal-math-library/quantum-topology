import Canon.Skein.BoundaryEdgeSurface
import Canon.Skein.BoundaryEdgeSurface.TwoPMarked
import Canon.Skein.MarkedSurface
import Canon.Skein.Muller.Cluster
import Canon.Skein.Muller.SkeinAlgebra
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The skein algebra of a marked surface and its quantum cluster algebra

Muller's theorem that, inside the skew field of fractions of the skein algebra of a triangulated
marked surface, the quantum cluster algebra of the seed of the triangulation, the skein algebra
localized at the boundary arcs and the quantum upper cluster algebra coincide when every
component has at least two marked points; and the form of Karuo and Korinman, for marked
surfaces with boundary edges, with the two inclusions that hold for every triangulated surface.
-/

open scoped Manifold ContDiff LaurentPolynomial

universe u w z

namespace Skein.MullerSkein

/-- **Muller's theorem** (Theorem 9.8). Let `S` be a compact marked surface, with the finite set
of its marked points on the boundary, of complement `U`, at least two of them in every connected
component of `S`, and let `Δ` be a triangulation of the marked surface. Take the skein algebra of
the marked surface over Muller's ground ring `ℤ[q^{1/2}, q^{-1/2}]`, the Laurent polynomials in
the formal variable `q^{1/2}`, at the parameter `q`. Then the skein algebra has a skew field of
fractions, and in every skew field of fractions `K` of it there is a quantum seed of the
triangulation, with the classes of the edges as its cluster variables and the boundary edges
frozen, for which the quantum cluster algebra, the skein algebra localized at the boundary arcs
and the quantum upper cluster algebra are the same subalgebra of `K`.

Catalogue: qt-thm-muller-s-skein-algebra-cluster-algebra-coincidence-theorem
First proved or stated (we believe): Muller (2016), Skein and cluster algebras of marked surfaces. -/
theorem clusterAlgebra_eq_localizedAlgebra_eq_upperClusterAlgebra
    {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (U : TopologicalSpace.Opens S) (MS : Skein.MarkedSurface S (U : Set S)ᶜ)
    (h2 : ∀ s : S, ((U : Set S)ᶜ ∩ connectedComponent s).Nontrivial)
    {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
    (Δ : Surface.IdealTriangulation U F E)
    (hΔ : IsTriangulation MS.orientation Δ) :
    (∃ (K : Type u) (_ : DivisionRing K) (_ : Algebra ℤ[T;T⁻¹] K)
        (φ : mullerSkeinAlgebra MS.orientation ((U : Set S)ᶜ) ℤ[T;T⁻¹]
          ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 2) →ₐ[ℤ[T;T⁻¹]] K),
        IsSkewFieldOfFractions φ.toRingHom) ∧
      ∀ {K : Type z} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]
        (φ : mullerSkeinAlgebra MS.orientation ((U : Set S)ᶜ) ℤ[T;T⁻¹]
          ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 2) →ₐ[ℤ[T;T⁻¹]] K),
        IsSkewFieldOfFractions φ.toRingHom →
        ∃ (ex : Finset E)
          (Sd : Cluster.QuantumSeed (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit K ex)
          (L : Subalgebra ℤ[T;T⁻¹] K),
          IsTriangulationSeed MS.orientation (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit Δ φ Sd ∧
          IsLocalizedAlgebra MS.orientation (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit Δ φ L ∧
          Sd.clusterAlgebra = L ∧ L = Sd.upperClusterAlgebra := sorry

/-- **Theorem of Karuo and Korinman** (Theorem 5.8), after Muller. Let `(S, A)` be a connected
marked surface with boundary edges: a compact oriented surface `S` with a finite set `A` of
pairwise disjoint arcs in its boundary, the boundary edges, of union the complement of `U`; and
let `T` be a triangulation of the marked surface. Let `R` be a commutative domain with a unit `v`
in the place of `A^{1/2}`, and take the Müller skein algebra over `R` at the parameter `v ^ 2`.
Then the Müller algebra has a skew field of fractions, and in every skew field of fractions `K`
of it there is a quantum seed of the triangulation, with the classes of the edges as its cluster
variables and the boundary edges of `T`, the corner arcs, frozen, such that the quantum cluster
algebra of the seed is contained in the Müller algebra localized at the corner arcs, which is
contained in the quantum upper cluster algebra; and if the marked surface is 2P-marked, which
for a triangulated surface says that it has at least two boundary edges, the three subalgebras
of `K` are equal.

Catalogue: qt-thm-quantum-cluster-algebra-m-ller-algebra-and-upper-cluster-alg
Convention: the boundary edges of the marked surface are the ideal vertices of the triangulation, whose own boundary edges are the corner arcs; the ground ring is a domain, without which the Müller algebra has no skew field of fractions.
First proved or stated (we believe): Muller (2016), Skein and cluster algebras of marked surfaces. -/
theorem clusterAlgebra_le_localizedAlgebra_le_upperClusterAlgebra
    {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (A : Set (Set S)) (MS : Skein.BoundaryEdgeSurface S A) (U : TopologicalSpace.Opens S)
    (hU : (U : Set S)ᶜ = ⋃₀ A)
    {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
    (T : Surface.IdealTriangulation U F E)
    (hT : IsTriangulation MS.orientation T) {R : Type w} [CommRing R] [IsDomain R] (v : Rˣ) :
    (∃ (K : Type (max u w)) (_ : DivisionRing K) (_ : Algebra R K)
        (φ : mullerSkeinAlgebra MS.orientation ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K),
        IsSkewFieldOfFractions φ.toRingHom) ∧
      ∀ {K : Type z} [DivisionRing K] [Algebra R K]
        (φ : mullerSkeinAlgebra MS.orientation ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K),
        IsSkewFieldOfFractions φ.toRingHom →
        ∃ (ex : Finset E) (Sd : Cluster.QuantumSeed v K ex) (L : Subalgebra R K),
          IsTriangulationSeed MS.orientation v T φ Sd ∧
          IsLocalizedAlgebra MS.orientation v T φ L ∧
          Sd.clusterAlgebra ≤ L ∧ L ≤ Sd.upperClusterAlgebra ∧
          (MS.IsTwoPMarked → Sd.clusterAlgebra = L ∧ L = Sd.upperClusterAlgebra) := sorry

end Skein.MullerSkein
