/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerSkein.Main
import Canon.Bridge.Proofs.MullerSkein.PointCase
import Canon.Skein.Muller.Cluster.Statements

/-!
# The skein algebra of a marked surface and its quantum cluster algebra: proofs

A triangulated marked surface has a copy on which the algebra of links with simultaneous crossings
and the skein algebra of marked tangles are isomorphic by lifting links, the links on an edge
going to the class of the edge. Along this isomorphism the seed, the bounds and the equalities
pass from the algebra of links, where they are proved by quantum traces and mutations. The
theorem for surfaces with boundary edges is in `Proofs.BoundaryEdges`.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

universe u z

namespace Skein.MullerSkein

/-- **Muller's theorem** (Theorem 9.8): the quantum cluster algebra, the localized skein algebra
and the quantum upper cluster algebra coincide.

Route: Muller cites his Theorems 7.15 and 9.7. The two inclusions of Theorem 7.15 are in
`Canon.MarkedSurface.exists_seed_and_bounds_any`, whose equalities rest on Theorem 9.7,
`Canon.TriangleGluing.quantumClusterAlgebra_eq_upper_of_gluing`. Both speak of the algebra of
links; they pass to the skein algebra of marked tangles by
`Skein.MullerSkein.clusterAlgebra_eq_of_comparison`. Departure: the two algebras are first shown
isomorphic (`Canon.IdealTriangulation.exists_bijective_algHom_liftValue`): onto, as every tangle
is isotopic to a lift (`Canon.MarkedSurface.exists_mk_eq_smul_liftClass`); into, as the slide
of the ends of links off the marked points factors through it
(`Links5.exists_algHom_apply_eq_shiftHom`) and is injective by its quantum trace
(`Canon.MarkedSurface.BoundaryMarked.exists_balancedTrace`). -/
theorem clusterAlgebra_eq_localizedAlgebra_eq_upperClusterAlgebra_proved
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
          Sd.clusterAlgebra = L ∧ L = Sd.upperClusterAlgebra :=
  clusterAlgebra_eq_of_comparison.{u, z} U MS h2 Δ hΔ _ fun _ hM TT =>
    TT.exists_bijective_algHom_liftValue hM _

end Skein.MullerSkein

end
