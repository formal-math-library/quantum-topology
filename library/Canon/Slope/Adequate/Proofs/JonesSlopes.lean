import Canon.Bridge.Proofs.Slope.AdequateJones
import Canon.Lemmas.Slope.ClusterSlopes
import Canon.Slope.Adequate.Statements

/-!
# Jones slopes of adequate knots: proof

An adequate knot has two Jones slopes, those of its two state surfaces.

## Main results

* `Slope.jonesSlopes_of_adequate_knot_proved`
-/

noncomputable section

open scoped Manifold Topology
open Filter

namespace Slope

/-- **Two integral Jones slopes of an adequate knot.**  A non-trivial knot with an adequate
diagram has exactly two Jones slopes, both integers and both boundary slopes, and shifting the
colour by one changes neither set of cluster points.

Route: the proof of Theorem 1 of Futer, Kalfagianni and Purcell. For an adequate diagram `D₀` the
limits are `2 c₊` and `-2 c₋` by their Lemma 6 (`Slope.clusterSlopes_maxQDegree_of_isBAdequate`,
`Slope.clusterSlopes_minQDegree_of_isAAdequate`), where the degrees of the brackets of the cables
of an adequate diagram, quoted from Lickorish, are those of
`LinkPoly.coeff_multiBracket_chebyshevS_top_ne_zero`. These are the slopes of the two state
surfaces, their Lemma 5 (`Diagram.PD.IsDiagramOfSphere.isBoundarySlope_two_mul`,
`Diagram.PD.IsDiagramOfSphere.isBoundarySlope_neg_two_mul`), and differ as a non-trivial knot has
crossings in every diagram (`Diagram.PD.IsDiagramOfSphere.jonesSlopes_of_adequate`). Departures:
Theorem 3, that the state surfaces are essential, is proved instead of quoted, through injectivity
on fundamental groups (`Canon.StateSurface.Crossings.exists_rayTube`); that the degrees are
those of every diagram of the knot is proved from the invariance of the coloured Jones polynomials
(`Diagram.PD.IsDiagramOfSphere.coloredJonesRatio_eq`), and the shift of the colour is a statement
on cluster points (`Slope.clusterSlopes_shift`). -/
theorem jonesSlopes_of_adequate_knot_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere)
    (hA : ∃ (D₀ : Diagram.PD) (o₀ : D₀.Orientation), D₀.IsDiagramOfSphere o₀ K ∧ D₀.IsAdequate)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o K) :
    (∃ s t : ℤ, s ≠ t ∧
      jonesSlopes D o ∪ lowerJonesSlopes D o = {(s : ℝ), (t : ℝ)} ∧
      Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K s 1 ∧
      Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K t 1) ∧
    {x : ℝ | MapClusterPt x atTop fun n : ℕ =>
        4 * ((LinkPoly.maxQDegree (LinkPoly.coloredJonesRatio D o (n + 1)) : ℚ) : ℝ) /
          (n : ℝ) ^ 2} = jonesSlopes D o ∧
    {x : ℝ | MapClusterPt x atTop fun n : ℕ =>
        4 * ((LinkPoly.minQDegree (LinkPoly.coloredJonesRatio D o (n + 1)) : ℚ) : ℝ) /
          (n : ℝ) ^ 2} = lowerJonesSlopes D o := by
  obtain ⟨D₀, o₀, h₀, had⟩ := hA
  obtain ⟨s, t, hst, hmax, hmin, hs, ht⟩ := hD.jonesSlopes_of_adequate h₀ had hK
  refine ⟨⟨s, t, hst, by rw [hmax, hmin, Set.singleton_union], hs, ht⟩, ?_, ?_⟩
  · exact clusterSlopes_shift fun n =>
      ((LinkPoly.maxQDegree (LinkPoly.coloredJonesRatio D o n) : ℚ) : ℝ)
  · exact clusterSlopes_shift fun n =>
      ((LinkPoly.minQDegree (LinkPoly.coloredJonesRatio D o n) : ℚ) : ℝ)

end Slope

end
