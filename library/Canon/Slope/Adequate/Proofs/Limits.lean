import Canon.Bridge.Proofs.Slope.AdequateJones
import Canon.Slope.Adequate.Statements

/-!
# Jones slopes of `A`- and `B`-adequate diagrams: proof

The extreme degrees of the coloured Jones polynomials of a diagram that is adequate on one side
grow like the slope of its state surface, which is essential.

## Main results

* `Slope.tendsto_qDegree_of_adequate_proved`
-/

noncomputable section

open scoped Manifold Topology
open Filter

namespace Slope

/-- **Jones slopes of adequate diagrams.**  For an `A`-adequate diagram of a knot the lowest degrees
`4 j*(n) / n²` converge to a boundary slope of the knot, and for a `B`-adequate diagram the highest
degrees `4 j(n) / n²` do.

Route: the proof of Theorem 1 of Futer, Kalfagianni and Purcell. The limits are `-2 c₋` and `2 c₊`
by their Lemma 6 (`LinkPoly.qDegree_coloredJonesRatio_of_isAdequate`), which rests on the extreme
degree of the bracket of an adequate diagram, a lemma of Lickorish
(`LinkPoly.coeff_multiBracket_chebyshevS_eq_zero_of_top_lt`,
`LinkPoly.coeff_multiBracket_chebyshevS_top_ne_zero`), and these are the slopes of
the two state surfaces by their Lemma 5 (`Diagram.PD.IsDiagramOfSphere.isBoundarySlope_neg_two_mul`,
`Diagram.PD.IsDiagramOfSphere.isBoundarySlope_two_mul`); together this is
`Diagram.PD.IsDiagramOfSphere.tendsto_minQDegree` and
`Diagram.PD.IsDiagramOfSphere.tendsto_maxQDegree`. Departure: Theorem 3, that the state surfaces
are essential, is proved instead of quoted, through injectivity on fundamental groups
(`Canon.StateSurface.Crossings.exists_rayTube`). -/
theorem tendsto_qDegree_of_adequate_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o K) :
    (D.IsAAdequate → ∃ a b : ℤ, b ≠ 0 ∧
      Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b ∧
      Tendsto (fun n : ℕ =>
        4 * ((LinkPoly.minQDegree (LinkPoly.coloredJonesRatio D o n) : ℚ) : ℝ) / (n : ℝ) ^ 2)
        atTop (𝓝 ((a : ℝ) / b))) ∧
    (D.IsBAdequate → ∃ a b : ℤ, b ≠ 0 ∧
      Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b ∧
      Tendsto (fun n : ℕ =>
        4 * ((LinkPoly.maxQDegree (LinkPoly.coloredJonesRatio D o n) : ℚ) : ℝ) / (n : ℝ) ^ 2)
        atTop (𝓝 ((a : ℝ) / b))) := by
  refine ⟨fun hA => ?_, fun hB => ?_⟩
  · obtain ⟨s, hs, hlim⟩ := hD.tendsto_minQDegree hA
    exact ⟨s, 1, one_ne_zero, hs, by simpa using hlim⟩
  · obtain ⟨s, hs, hlim⟩ := hD.tendsto_maxQDegree hB
    exact ⟨s, 1, one_ne_zero, hs, by simpa using hlim⟩

end Slope

end
