/-
Proofs: the Seiberg-Witten counts of a homology `S¹ × S²` and its Alexander polynomial.
-/
import Canon.SeibergWitten.Chamber.Statements
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.FormulaInstance

/-!
# The Meng-Taubes formula for a homology `S¹ × S²`

The level sums of the monopole series of a closed model of `M` are computed by the rules of
surgery from the normalised Alexander polynomial and read as counts of single structures.
-/

universe u

open scoped Manifold ContDiff LaurentPolynomial algebraMap
open AlgebraicTopology Set Module

namespace SeibergWitten

/-- **Meng-Taubes formula for a homology `S¹ × S²` (Donaldson, (2)).**

Route: the cited proof is a sketched gluing proof over surfaces; here the gluing is along tori. In
place of its Proposition 12, which gives the coefficients of the Alexander polynomial as traces on
exterior powers, the polynomial is a Milnor torsion times `(T - 1) ^ 2`,
`Alexander.exists_milnorTorsion_of_homeomorph`, and its symmetry, there a consequence of Poincaré
duality, comes from that of the closed braid of the surgery presentation,
`Burau.associated_invert_of_torsion`; for the decomposition into elementary pieces,
`TorsionSide.exists_surgeryPresentation_torsion`; for the gluing axiom and the computations of its
Section 3, `TorsionSide.Comparison.monopoleCounts` over `MengTaubes.OnData.capping_rule`,
`MengTaubes.OnData.gluing_rule` and `MengTaubes.OnData.persistence`, with
`MengTaubes.exists_braidSystem`; for formula (15), `MengTaubes.formula_of_counts`; for the count of
a structure in the chamber of small perturbations, `MengTaubes.exists_sign_hasStretchedCount_level`
and `MengTaubes.formula_of_stretched`. Departures: no vortex moduli spaces, traces on exterior
powers or symplectic representations, so none of Lemmas 19 and 22 to 24: the pieces are exteriors of
links, found from crossings and twists of closed braids, and the overall sign left open there is the
`ε` here. -/
theorem isMonopoleCount_eq_sum_alexander_coeff_of_mem_smallPerturbations_proved
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M)
    (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (ht : ∀ h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M), ∃ j : ℤ, h = j • t)
    (ht' : ∀ j : ℤ, j • t = 0 → j = 0) :
    (∃ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial M Δ) ∧
    ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial M Δ → ∃ ε : ℤˣ, ∀ d : ℕ, 0 < d →
      (∃ S : SmoothEulerStructure (𝓡∂ 3) M,
        IsHalfChernClass o S (QuotientAddGroup.mk (d • t))) ∧
      ∀ S : SmoothEulerStructure (𝓡∂ 3) M, IsHalfChernClass o S (QuotientAddGroup.mk (d • t)) →
        ∀ g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun x : M => TangentSpace (𝓡∂ 3) x),
        (∀ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
          (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
          (u : (x : M) → TangentSpace (𝓡∂ 3) x)
          (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u) (k : ℕ)
          (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x, ((he.toBasisAt (mem_univ x)).reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
          (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) →
          ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
            (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M)) →
          SmoothEulerStructure.mk u hu = S → 2 ≤ k →
          η ∈ smallPerturbations he u k → IsSuitable he u k η →
          IsMonopoleCount he u η (ε * ∑ᶠ j : ℕ, (j : ℤ) * Δ.coeff ((d : ℤ) + j))) ∧
        ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
          (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
          (u : (x : M) → TangentSpace (𝓡∂ 3) x)
          (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u) (k : ℕ)
          (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x, ((he.toBasisAt (mem_univ x)).reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
          (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
          ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
            (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M)) ∧
          SmoothEulerStructure.mk u hu = S ∧ 2 ≤ k ∧
          η ∈ smallPerturbations he u k ∧ IsSuitable he u k η :=
  MengTaubes.formula_of_data M o t ht ht'

end SeibergWitten
