/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.Muller.Cluster.Proofs

/-!
# The quantum seed of a triangulation exists

## Main results

* `Skein.MullerSkein.exists_isTriangulationSeed`: each triangulation of a marked surface has a
  quantum seed in each skew field of fractions of the skein algebra.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

universe u z

namespace Skein.MullerSkein

/-- **The quantum seed of a triangulation** (Muller's Proposition 7.8): each triangulation `Δ` of a
marked surface has a quantum seed in each skew field of fractions of the skein algebra over
`ℤ[v, v⁻¹]`. -/
theorem exists_isTriangulationSeed
    {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (U : TopologicalSpace.Opens S) (MS : Skein.MarkedSurface S (U : Set S)ᶜ)
    (h2 : ∀ s : S, ((U : Set S)ᶜ ∩ connectedComponent s).Nontrivial)
    {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
    (Δ : Surface.IdealTriangulation U F E) (hΔ : IsTriangulation MS.orientation Δ)
    {v : ℤ[T;T⁻¹]ˣ} (hv : v.1 = LaurentPolynomial.T 1)
    {K : Type z} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]
    (φ : mullerSkeinAlgebra MS.orientation ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K)
    (hφ : IsSkewFieldOfFractions φ.toRingHom) :
    ∃ (ex : Finset E) (Sd : Cluster.QuantumSeed v K ex),
      IsTriangulationSeed MS.orientation v Δ φ Sd := by
  obtain rfl : (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit = v := Units.ext hv.symm
  obtain ⟨ex, Sd, _, h, _⟩ :=
    (clusterAlgebra_eq_localizedAlgebra_eq_upperClusterAlgebra_proved.{u, z} U MS h2 Δ hΔ).2 φ hφ
  exact ⟨ex, Sd, h⟩

end Skein.MullerSkein

end
