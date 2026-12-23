/-
Tests for the standard plane diagram of the unlink.
-/
import Canon.Published3.Diagram.PlaneUnlink
import Canon.Diagram.PlaneConnected
import Canon.Diagram.Projection
import Canon.Knot.UnlinkModel
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Lemmas.Knot.TrivialLink

namespace Published3

namespace PlaneUnlinkSanity

open Diagram Diagram.PlaneDiagram

/-- The `i`-th circle is `t ↦ (3 i + cos t, sin t)`. -/
theorem planeUnlinkDiagram_apply (n : ℕ) (i : Fin n) (t : ℝ) :
    planeUnlinkDiagram n i t = !₂[3 * (i : ℝ) + Real.cos t, Real.sin t] := by
  simp [planeUnlinkDiagram, PlaneCurve.circleAt]

/-- The diagram has no crossings. -/
theorem crossings_planeUnlinkDiagram (n : ℕ) : (planeUnlinkDiagram n).crossings = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨i, j, s, t, rfl, h, hne⟩
  exact hne (PlaneCurve.circles_injective n i j s t h.symm)

/-- Different circles are disjoint. -/
theorem disjoint_range_planeUnlinkDiagram {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Disjoint (Set.range (planeUnlinkDiagram n i)) (Set.range (planeUnlinkDiagram n j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, h⟩
  exact hij (PlaneCurve.circles_injective n i j s t h.symm).1

/-- The `i`-th curve runs over the round circle of radius `1` about the point `(3 i, 0)`; so no
circle meets the disc that another one bounds. -/
theorem range_planeUnlinkDiagram (n : ℕ) (i : Fin n) :
    Set.range (planeUnlinkDiagram n i) = Metric.sphere (!₂[3 * (i : ℝ), 0]) 1 := by
  ext p
  rw [mem_sphere_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  constructor
  · rintro ⟨t, rfl⟩
    rw [planeUnlinkDiagram_apply]
    simp
  · intro h
    have hz : ‖(⟨p 0 - 3 * (i : ℝ), p 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
      simpa [sq] using h
    refine ⟨(⟨p 0 - 3 * (i : ℝ), p 1⟩ : ℂ).arg, ?_⟩
    have hc := Complex.norm_mul_cos_arg (⟨p 0 - 3 * (i : ℝ), p 1⟩ : ℂ)
    have hs := Complex.norm_mul_sin_arg (⟨p 0 - 3 * (i : ℝ), p 1⟩ : ℂ)
    rw [hz, one_mul] at hc hs
    rw [planeUnlinkDiagram_apply, hc, hs]
    ext j
    fin_cases j <;> simp

/-- Every circle is run through counterclockwise: its centre is always on the left. -/
theorem planeDet_planeUnlinkDiagram (n : ℕ) (i : Fin n) (t : ℝ) :
    planeDet (deriv (planeUnlinkDiagram n i) t) (!₂[3 * (i : ℝ), 0] - planeUnlinkDiagram n i t) =
      1 := by
  have h : deriv (planeUnlinkDiagram n i) t = !₂[-Real.sin t, Real.cos t] :=
    PlaneCurve.deriv_circleAt _ _ t
  rw [h, planeUnlinkDiagram_apply]
  simp [planeDet]
  linear_combination Real.sin_sq_add_cos_sq t

/-- The diagram is the vertical projection of the link of `n` unit circles in a plane. -/
theorem eq_splitCircles (n : ℕ) : planeUnlinkDiagram n = PlaneExample.splitCircles n :=
  PlaneDiagram.ext (fun i t => by rw [planeUnlinkDiagram_apply, PlaneExample.splitCircles_apply])
    fun i t => ⟨False.elim, fun h => by
      obtain ⟨j, s, h1, h2⟩ := (PlaneExample.splitCircles n).isOver_crossing h
      exact (PlaneExample.crossings_splitCircles n).subset ⟨i, j, t, s, rfl, h1.symm, h2⟩⟩

/-- It is a diagram of the unlink `U_n`. -/
theorem isDiagramOf_unlinkModel (n : ℕ) :
    (planeUnlinkDiagram n).IsDiagramOf (Knot.unlinkModel n) := by
  rw [eq_splitCircles]
  exact (PlaneExample.splitCircles_isDiagramOf_unlink n).of_isotopic
    (Knot.unlink_isotopic_trivialLink n)

/-- Two circles are no diagram of the Hopf link. -/
theorem not_isDiagramOf_hopfLink : ¬ (planeUnlinkDiagram 2).IsDiagramOf Knot.hopfLink := by
  rw [eq_splitCircles]
  exact fun h => Knot.not_isotopic_hopfLink_unlink
    (h.isotopic (PlaneExample.splitCircles_isDiagramOf_unlink 2))

/-- One circle is the trivial diagram of a knot. -/
theorem isTrivial_planeUnlinkDiagram_one : (planeUnlinkDiagram 1).IsTrivial :=
  crossings_planeUnlinkDiagram 1

end PlaneUnlinkSanity

end Published3
