/-
Proofs: the Seiberg-Witten invariants of a three-manifold are coefficients of its torsion.
-/
import Canon.SeibergWitten.Invariant.Statements
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.TuraevInstance

/-!
# Turaev's theorem

A manifold with positive first Betti number is surgery on a link with no meridian of finite
order.  The counts of the monopoles satisfy the filling equations of this presentation and the
torsion its surgery formula, with one translate, so they determine the same coefficients.
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology

namespace SeibergWitten

/-- **Turaev, (12.1.a).**

Route: the cited proof rests on Turaev's earlier papers, read in the form given in Appendix 3.  For the
integrality of the torsion, `SmoothEulerStructure.exists_groupRing_eq_maximalAbelianTorsion`; for
the identification of vector fields with Euler structures,
`SmoothEulerStructure.exists_torsor_halfSpace`; for the independence of the count of the metric and
the perturbation (Meng and Taubes), `TorsionSide.isInvariant_iff_eq_of_count`; for the comparison
of the invariant with the torsion (Turaev, Torsion invariants of Spin-c structures and its sequel),
`MengTaubes.turaev_of_data`: the manifold is surgery on a link with a surgery formula for the
torsion, `TorsionSide.exists_surgery_data`, the series of a link exterior is its Conway function,
`TorsionSide.BraidExteriors.exists_parallelSeries_conway`, and the excision formula is the filling
equation over the structures, `MengTaubes.exists_surgery_fillings`.
Departures: the uniqueness of functions with the axioms of Appendix 3 and its duality of the
torsion are not used: the counts and the torsion have one filling equation, structure by
structure.  The monopoles are counted on pieces with torus ends,
`TorsionSide.Comparison.monopoleCounts` over `MengTaubes.OnData.capping_rule`,
`MengTaubes.OnData.gluing_rule` and `MengTaubes.OnData.persistence`, the exteriors of closed
braids by crossings and twists, `MengTaubes.exists_braidSystem`, and the sign is the product of
those of the filling equation and of the surgery formula.  The invariant has finite support
because the torsion has finitely many coefficients, not by bounds for the monopoles. -/
theorem isInvariant_iff_eq_coeff_maximalAbelianTorsion_proved
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hb : 2 ≤ bettiNumber 1 M)
    (w : HomologyOrientation M) :
    (∀ e : SmoothEulerStructure (𝓡∂ 3) M,
      ∃ x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))),
        ∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔
          q = algebraMap _ _ x) ∧
    (∃ ε : ℤˣ, ∀ e : SmoothEulerStructure (𝓡∂ 3) M,
      ∃ x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))),
        (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔
          q = algebraMap _ _ x) ∧
        ∀ n : ℤ, IsInvariant o e n ↔ n = ε * x.coeff 1) ∧
    {e : SmoothEulerStructure (𝓡∂ 3) M | ∃ n : ℤ, n ≠ 0 ∧ IsInvariant o e n}.Finite :=
  (MengTaubes.turaev_of_data M o (one_le_two.trans hb) w).1 hb

end SeibergWitten
