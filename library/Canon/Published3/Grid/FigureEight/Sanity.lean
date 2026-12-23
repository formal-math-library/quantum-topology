/-
Tests for the grid diagram of the figure-eight knot.
-/
import Canon.Published3.Grid.FigureEight
import Canon.Knot.FigureEight.Sanity
import Canon.Knot.SphereMirror.Sanity
import Canon.Lemmas.KnotFloer.GenusOneTop.Presentations
import Canon.Published3.Grid.Crossing
import Canon.Published3.Grid.Symmetry.Sanity

/-!
# Tests for the grid diagram of the figure-eight knot

* The diagram presents the figure-eight knot, and only this knot: neither the unknot nor a trefoil.
* Its picture has four crossings.
* Its reflection in a vertical line presents the same knot.
-/

namespace Published3.Grid.FigureEightTest

open scoped Manifold

/-- Example. The diagram presents the figure-eight knot: its columns spell the braid
`σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, of which this knot is the closure. -/
theorem presents_figureEight : figureEight.Presents Knot.figureEight.toSphere := by
  refine Grid.Diagram.presents_of_isClosure (N := 3)
    (w := [(0, true), (1, false), (0, true), (1, false)]) _ 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  rw [Braid.ClosedBraid.mk_figureEightWord]
  exact Braid.ClosedBraid.isClosure_figureEight

/-- Value. The knots that the diagram presents are exactly the figure-eight knots. -/
theorem presents_iff {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    figureEight.Presents K ↔ K.IsotopicB Knot.figureEight.toSphere :=
  ⟨fun h => h.isotopic presents_figureEight, fun h => presents_figureEight.of_isotopic h.symm⟩

/-- Non-example. The diagram presents neither the unknot nor a trefoil. -/
theorem not_presents : ¬ figureEight.Presents Knot.unknot.toSphere ∧
    ¬ figureEight.Presents Knot.leftTrefoil.toSphere ∧
      ¬ figureEight.Presents Knot.rightTrefoil.toSphere := by
  obtain ⟨h₁, h₂, h₃⟩ := Knot.FigureEightSanity.not_isotopic_unknot_trefoil
  exact ⟨fun h => h₁ (Knot.Link.isotopic_toSphere_iff.1 (presents_iff.1 h).symm),
    fun h => h₂ (Knot.Link.isotopic_toSphere_iff.1 (presents_iff.1 h).symm),
    fun h => h₃ (Knot.Link.isotopic_toSphere_iff.1 (presents_iff.1 h).symm)⟩

/-- Value. The picture of the diagram has four crossings. -/
theorem card_crossings :
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p => IsCrossing figureEight p.1 p.2).card =
      4 := by
  decide +kernel

/-- Property. The reflection of the diagram in a vertical line presents the figure-eight knot as
well: this knot is isotopic to its mirror image. -/
theorem presents_reflect_figureEight :
    (reflect figureEight).Presents Knot.figureEight.toSphere := by
  have h := presents_reflect presents_figureEight
  rw [← Knot.SphereMirrorSanity.toSphere_mirror] at h
  exact h.of_isotopic (Knot.Link.isotopic_toSphere_iff.2 Knot.figureEight_isotopic_mirror.symm)

end Published3.Grid.FigureEightTest
