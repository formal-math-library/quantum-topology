/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerSkein.Collapse.Assembly
import Canon.Bridge.Proofs.MullerSkein.Collapse.Main
import Canon.Skein.Muller.Cluster.Statements

/-!
# The Müller algebra of a surface with boundary edges: proof of the bounds

For a triangulated surface with boundary edges the seed, the bounds and the equalities are proved
on a model in which the edges collapse to marked points, where lifting links identifies the
algebra of links with the skein algebra of the edges.
-/

noncomputable section

open scoped Manifold ContDiff

universe u w z

namespace Skein.MullerSkein

/-- **Theorem of Karuo and Korinman** (Theorem 5.8): the quantum cluster algebra is contained in
the localized Müller algebra and this in the quantum upper cluster algebra, with equality for
2P-marked surfaces.

Route: the two parts are Muller's Theorems 7.16 and 9.7. For the algebra of links of a model
in which each boundary edge collapses to a marked point both are in
`Canon.MarkedSurface.exists_seed_and_bounds_any`. Beneath the first are two results of Muller.
Every seed of the class comes from a triangulation, as flips mutate seeds (Theorem 7.9):
`Canon.MarkedSurface.exists_isSeedModel_any`, with the flips of
`Canon.MarkedSurface.hasExchangeFlips`. The localized algebra lies in the quantum torus of each
triangulation (Theorem 6.14): `Canon.MarkedSurface.BoundaryMarked.hasBalancedTraces_any`, by a
quantum trace and not by an Ore localization; the same trace gives the quantum seed of a
triangulation (Proposition 7.8), in
`Canon.IdealTriangulation.exists_seed_and_localized_of_balancedTrace`. The second is
`Canon.TriangleGluing.quantumClusterAlgebra_eq_upper_of_gluing`, where Muller's criterion
(Lemma 8.13) is `Canon.QuantumSeed.quantumUpperClusterAlgebra_le_of_mem_class`, and the pairs of
edges that it needs (Lemma 9.6) come from `Canon.TriangleGluing.exists_sink_or_source`. In place of
cutting the surface along an arc (Propositions 9.1 and 9.3) the edge is frozen in the triangulation
itself (`Canon.TriangleGluing.exists_sink_of_isSurfaceMatrix`). Both parts pass to the surface with
boundary edges by `Skein.MullerSkein.clusterAlgebra_le_of_comparison`.
Departure: the Müller algebra of the edges is first shown isomorphic to that algebra of links
(`Canon.IdealTriangulation.exists_bijective_comp_algHom_liftValue`): onto, as every tangle on the
edges is isotopic to one on the points; into, as monomials in the edges stay independent under
the quantum trace of the surface with a gap in each edge of its boundary. -/
theorem clusterAlgebra_le_localizedAlgebra_le_upperClusterAlgebra_proved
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
          (MS.IsTwoPMarked → Sd.clusterAlgebra = L ∧ L = Sd.upperClusterAlgebra) :=
  clusterAlgebra_le_of_comparison.{u, w, z} A MS U hU T hT v
    fun _ hM TT _ _ _ MS₀ hV hc Ψ _ hΨ =>
      TT.exists_bijective_comp_algHom_liftValue hM MS₀ hV hc v Ψ hΨ

end Skein.MullerSkein

end
