/-
The slope conjectures for iterated torus knots and iterated cables of adequate knots: proof.
-/
import Canon.Bridge.Proofs.Knot.Cable
import Canon.Bridge.Proofs.Slope.CableDegrees
import Canon.Bridge.Proofs.Slope.MirrorBranches
import Canon.Bridge.Proofs.Slope.Realized.AdequateSphere
import Canon.Bridge.Proofs.Slope.RealizedConjectures
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Slope.QuasiPolynomialTail
import Canon.Slope.Cabling.Statements

/-!
# The slope conjectures for iterated torus knots: proof

By induction on the cablings every branch of both extreme degrees is realised by an injective
surface that is straight near the boundary torus.
-/

open scoped Manifold
open Filter

namespace Slope

/-- Iterated torus knots and iterated cables of adequate knots satisfy the slope conjecture, and
every branch of both extreme degrees is realised by an essential surface, the lowest as the
highest of the mirror image.

Route: the induction of Theorem 3.9 of Kalfagianni and Tran, run for both extreme degrees at once
(`Canon.Knot.IsNontrivialCable.isRealizedEverywhere`). It starts from the unknot, with the disc, or
from a knot with an adequate diagram (`Canon.Knot.isRealizedEverywhere_of_isAdequate`), where their
Lemma 3.6 (`Canon.LinkDiagram.minQDegree_coloredJones_of_isAAdequate`) and Theorem 3.7
(`Canon.LinkDiagram.IsAAdequate.hasInjectiveSurface`) give `4 a = 2 c₊` and `2 b = v_B - c`, and the
mirror values, with `b ≤ 0` by their Lemma 3.8
(`Canon.LinkDiagram.stateCircles_le_of_isAdequate`). A cabling changes the degrees as in their
Proposition 3.2 (`Canon.CableDegree.IsBranched.cable`), by the cabling formula that they cite
(`Canon.Knot.IsCable.coloredJones_eq`), and the surfaces are the cabling annulus, a Seifert surface
for a torus knot (`Canon.CableSurface.hasInjectiveSurface_seifert`), or the surface glued in the
cable space from copies of that of the companion, with the Euler characteristic of their
Corollary 2.8 (`Canon.CableSurface.isPi1Injective_and_surfaces`). The lowest degree is the highest
of the mirror image (`Knot.HasMinDegreeSurfaces.hasMaxDegreeSurfaces_sphereMirror`). Departures:
their Theorem 2.2, which finds the surface in the cable space by homology (Lemma 2.7) and its shape
in the work of Gordon and Litherland, is replaced by an explicit glued surface. It is injective on
fundamental groups (`Canon.CableSurface.StraightSurface.isPi1Injective_horizontal`) and boundary
injective (`Canon.CableSurface.StraightSurface.isBoundaryInjective_horizontal`), which stands for
their Lemmas 2.4 and 2.5, as one sees by cutting the exterior along the incompressible companion
torus; the cabling annulus of Lemma 2.3 is treated in the same way
(`Canon.CableSurface.isPi1Injective_cablingAnnulus_of_knotted`). The degrees of torus knots, quoted
there, are the same Proposition 3.2 for cables of the unknot; the Seifert surface of a torus knot is
a fibre rather than chosen by genus; one-sided state surfaces are replaced by their doubles, with
twice the Euler characteristic and twice the circles; Theorem 3.7, quoted there, is proved. A cable
of the unknot with `|p| = 1` is again unknotted and is covered by the disc. -/
theorem slope_conjectures_iteratedTorusKnot_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsIteratedTorusKnot K ∨
      ∃ (K₀ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (l : List (ℤ × ℤ)),
        (∃ (D₀ : Diagram.PD) (o₀ : D₀.Orientation),
          D₀.IsDiagramOfSphere o₀ K₀ ∧ D₀.IsAdequate) ∧ Knot.IsIteratedCable l K₀ K) :
    Knot.SatisfiesSlopeConjecture K ∧
      (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
        ∃ Q : QuadraticQuasiPolynomial,
          (∀ᶠ n : ℕ in atTop,
            LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = Q.eval n) ∧
          lowerJonesSlopes D o = Set.range (fun n : ℕ => ((4 * Q.a n : ℚ) : ℝ))) ∧
      ∀ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        L = K ∨ L = K.sphereMirror →
        (∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L) ∧
        Knot.SatisfiesStrongSlopeConjecture L ∧
        ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L →
          ∃ P : QuadraticQuasiPolynomial,
            (∀ᶠ n : ℕ in atTop,
              LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) ∧
            jonesSlopes D o = Set.range (fun n : ℕ => ((4 * P.a n : ℚ) : ℝ)) ∧
            jonesLinearTerms D o = Set.range (fun n : ℕ => ((2 * P.b n : ℚ) : ℝ)) ∧
            ∀ n : ℕ, ∃ (T : Knot.Tube L) (S : Set ↥T.exterior),
              T.IsZeroFramed ∧ T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
              IsEssentialSurfaceOfSlope T S (4 * P.a n).num (4 * P.a n).den ∧
              (∀ x : ↥S, IsEmpty
                (↥(connectedComponent x) ≃ₜ
                  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
              eulerSlopeRatio ↥S (4 * P.a n).den = 2 * P.b n := by
  obtain ⟨hslope, hmax, hmin⟩ : Knot.SatisfiesSlopeConjecture K ∧
      Knot.HasMaxDegreeSurfaces K ∧ Knot.HasMinDegreeSurfaces K := by
    obtain ⟨L, hL⟩ := Knot.Link.exists_isotopic_toSphere K
    refine Canon.Knot.IsRealizedEverywhere.slopeConjectures ?_ hL
    rcases hK with hK | ⟨K₀, l, ⟨D₀, o₀, hD₀, hA⟩, hl⟩
    · exact (hK.toOther hL).isRealizedEverywhere
    · exact hl.otherInduction (P := Canon.Knot.IsRealizedEverywhere)
        (fun k hk => hD₀.isRealizedEverywhere hA hk) (fun hJ hc => hc.isRealizedEverywhere hJ) hL
  have hmax' : ∀ L, L = K ∨ L = K.sphereMirror → Knot.HasMaxDegreeSurfaces L := by
    rintro L (rfl | rfl)
    exacts [hmax, hmin.hasMaxDegreeSurfaces_sphereMirror]
  refine ⟨hslope, fun D o hD => ?_, fun L hL => ⟨Diagram.PD.exists_isDiagramOfSphere_link L,
    fun D o hD => ?_, fun D o hD => ?_⟩⟩
  · obtain ⟨R, hR, -⟩ := hmin D o hD
    exact ⟨R, hR, hD.lowerJonesSlopes_eq_range hR⟩
  · obtain ⟨P, hP, hS⟩ := hmax' L hL D o hD
    exact ⟨P, hP, fun n => ⟨n, hS n⟩⟩
  · obtain ⟨P, hP, hS⟩ := hmax' L hL D o hD
    exact ⟨P, hP, hD.jonesSlopes_eq_range hP,
      QuadraticQuasiPolynomial.setOf_linearClusterPt_eq_range hP, hS⟩

end Slope
