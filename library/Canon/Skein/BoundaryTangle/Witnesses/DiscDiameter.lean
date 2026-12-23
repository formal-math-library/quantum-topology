/-
A diameter of the closed disc as a tangle whose end locus is the boundary circle.
-/
import Canon.Lemmas.Skein.DiscArc.Convex
import Canon.Lemmas.Skein.TangleEnds
import Canon.Skein.BoundaryTangle.Witnesses.DiscBand

/-!
# A diameter of the closed disc

The vertical band over the diameter of the closed unit disc from the point `(1, 0)` to the point
`(-1, 0)`, with heights rising from `0` at the first end to `3` at the second, is a boundary
tangle of the thickened disc whose end locus is the whole boundary circle: its two ends lie over
the circle at different heights.  It is a tangle with an end on a compact surface.

## Main definitions and statements

* `Skein.DiscArc.isTangleParam_diameter`: the band is a boundary tangle.
* `Skein.DiscArc.diameterTangle`: the tangle without labels.
* `Skein.DiscArc.mem_endPoints_diameterTangle`: the point over `(1, 0)` at height `0` is an end
  point of it.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace Skein.DiscArc

/-- The point `(1, 0)` of the plane. -/
def east : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- The point `(1, 0)` lies on the unit circle. -/
theorem norm_east : ‖east‖ = 1 := by
  exact (PiLp.norm_single 2 (fun _ : Fin 2 => ℝ) 0 (1 : ℝ)).trans norm_one

/-- The chord from `(1, 0)` to `(-1, 0)` at time `t` is the point `(1 - 2 t, 0)`. -/
theorem chordArc_east (t : ℝ) : chordArc east (-east) t = (1 - 2 * t) • east := by
  rw [chordArc]
  module

/-- The vertical band over the diameter from `(1, 0)` to `(-1, 0)`, whose middle line rises from
height `0` to height `3`, is a boundary tangle of the thickened closed disc with end locus the
boundary circle. -/
theorem isTangleParam_diameter :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (ClosedBall 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => discBand (fun p => chordArc east (-east) p.1)
        (fun p => 3 * p.1 + 1 * p.2)) := by
  have hne : east ≠ -east := by
    intro h
    have h1 : ‖east + east‖ = 0 := by
      rw [norm_eq_zero]
      nth_rewrite 1 [h]
      exact neg_add_cancel east
    rw [← two_smul ℝ east, norm_smul, norm_east] at h1
    norm_num at h1
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, chordArc east (-east) t ∈ Metric.ball (0 : _) 1 := by
    intro t ht
    rw [chordArc_east, mem_ball_zero_iff, norm_smul, norm_east, mul_one, Real.norm_eq_abs,
      abs_lt]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hP : discPt east ∈ (𝓡∂ 2).boundary (ClosedBall 2) := by
    rw [ClosedBall.boundary_eq]
    change ‖(discPt east).val‖ = 1
    rw [discPt_val norm_east.le, norm_east]
  have hQ : discPt (-east) ∈ (𝓡∂ 2).boundary (ClosedBall 2) := by
    rw [ClosedBall.boundary_eq]
    change ‖(discPt (-east)).val‖ = 1
    rw [discPt_val (by rw [norm_neg, norm_east]), norm_neg, norm_east]
  refine isTangleParam_discBand (isPlanarBand_chordArc 3 hne one_pos hmem) norm_east
    (by rw [norm_neg, norm_east]) hP hQ fun _ s hs s' hs' => ?_
  have h1 := hs.2
  have h2 := hs'.1
  intro h
  norm_num at h
  linarith

/-- The diameter of the closed disc from `(1, 0)` to `(-1, 0)` as a tangle without labels whose
end locus is the boundary circle. -/
def diameterTangle : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (ClosedBall 2)) Unit :=
  arcTangle isTangleParam_diameter () ()

/-- The point over `(1, 0)` at height `0` is an end point of the diameter. -/
theorem mem_endPoints_diameterTangle :
    (discPt east, (0 : ℝ)) ∈ diameterTangle.endPoints := by
  refine ⟨(), (mem_arcTangle_ends isTangleParam_diameter () () () _).2
    ⟨0, ⟨by norm_num, by norm_num⟩, Or.inl ⟨rfl, ?_⟩⟩⟩
  rw [discBand, chordArc_east]
  norm_num

end Skein.DiscArc
