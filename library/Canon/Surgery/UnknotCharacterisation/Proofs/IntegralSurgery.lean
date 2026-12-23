/-
Integral surgery characterises the unknot: proof.
-/
import Canon.Surgery.UnknotCharacterisation.Proofs.Integral
import Canon.Surgery.UnknotCharacterisation.Proofs.UnknotSphere
import Canon.Surgery.UnknotCharacterisation.Statements

/-!
# Integral surgery characterises the unknot: proof

## Main results

* `Knot.isotopicB_unknot_of_integralSurgery_proved`
-/

noncomputable section

open Metric FurtherProofs.UnknotSurgery
open scoped Manifold ContDiff

namespace Knot

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

/-- Integral surgery characterises the unknot.

Route: Corollary 1.3 of Ozsváth and Szabó. A surgery on `K` that is one on the unknot is an L-space
(`Knot.isLSpace_of_homeomorph_surgery_unknot`). Their theorem on knots with lens space surgeries is
`FloerAnalysis.Surgery.lSpace_conclusions_of_triangles`, and Theorem 1.2, the detection of the
genus, is `FurtherProofs.GenusLevel.exists_le_nontrivial_gridHomology`, both over the field with
two elements and read from grid diagrams. Departure: that the Alexander polynomial is trivial does
not come from their surgery sequence and correction terms. Lescop's surgery formula makes its second
derivative at `1` vanish
(`FurtherProofs.IntegralGamma.gamma_eq_zero_of_integralSurgery_diffeomorphic_unknot`), and the
nonzero coefficients of the polynomial of a knot with a lens space surgery are `1` and `-1` in turn,
which leaves the polynomial `1` (`LaurentPolynomial.eq_one_of_alternating_of_gamma_eq_zero`). The
slopes `1` and `-1` are no exception: the surgery on the unknot is then the 3-sphere
(`FurtherProofs.UnknotSurgery.exists_homeomorphPreserves_sphere_of_unknot_surgery`), so a surgery
on `K` that gives the sphere is one that the unknot shares. -/
theorem isotopicB_unknot_of_integralSurgery_proved
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (T : Tube K) (hT : T.IsZeroFramed)
    (U : Tube unknot.toSphere) (hU : U.IsZeroFramed) (n : ℤ) (hn : n ≠ 0)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![n] ![1] oN) :
    (∀ f : M ≃ₜ N, oM.HomeomorphPreserves oN f → K.IsotopicB unknot.toSphere) ∧
      ((n = 1 ∨ n = -1) →
        (∃ g : N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          oN.HomeomorphPreserves (Manifold.sphereOrientation 3) g) ∧
        ∀ f : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          oM.HomeomorphPreserves (Manifold.sphereOrientation 3) f →
            K.IsotopicB unknot.toSphere) :=
  have key : ∀ f : M ≃ₜ N, oM.HomeomorphPreserves oN f → K.IsotopicB unknot.toSphere :=
    isotopicB_unknot_of_integralSurgery_homeomorph hT hU hn hM hN
  ⟨key, fun h1 => by
    obtain ⟨g, hg⟩ := exists_homeomorphPreserves_sphere_of_unknot_surgery hU h1 oN hN
    exact ⟨⟨g, hg⟩, fun f hf => key (f.trans g.symm) (hf.trans_of_isInteriorPoint
      (hg.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint)
      fun _ _ => BoundarylessManifold.isInteriorPoint)⟩⟩

end Knot

end
