/-
The loop around the puncture of the punctured disc with a marked point on its boundary.
-/
import Canon.Lemmas.Skein.TangleParamOpens
import Canon.Skein.Muller.Witnesses.MarkedLoop
import Canon.Surface.IdealTriangulation.Witnesses.PuncturedDisc

/-!
# The loop of the punctured disc

The closed disc without its centre, with the marked point `(-1, 0)` on its boundary circle, is a
marked surface with one puncture, and the folded ideal triangle of
`Surface.FoldedDisc.triangulation` has its vertex `2` at the puncture.  The loop
`Skein.MarkedLoop.loop` around the centre stays away from the centre, so it is a curve of the
punctured disc, and the vertical band over it is a tangle of the punctured disc with both ends
over the marked point.

## Main definitions and statements

* `Skein.PuncturedLoop.loop`: the loop around the puncture, as a curve of the punctured disc.
* `Skein.PuncturedLoop.isTangleParam_loop`, `Skein.PuncturedLoop.loopTangle`: the vertical band
  over the loop, with ends at heights further apart than its width, is a boundary tangle of the
  punctured disc with both ends over the marked point.
* `Skein.PuncturedLoop.verticalBand_loop_fst`: the band lies over the lifted loop
  `Skein.MarkedLoop.lift` of the folded triangle.
-/

open scoped Manifold ContDiff Topology
open Manifold Set

noncomputable section

namespace Skein

namespace PuncturedLoop

open Surface Surface.FoldedDisc

/-- The loop around the centre of the disc does not pass through the centre. -/
theorem loop_mem_punctured (t : ℝ) : MarkedLoop.loop t ∈ punctured := by
  intro h
  have hn : ‖(MarkedLoop.loop t).val‖ = MarkedLoop.rad (MarkedDisc.clamp t) := by
    rw [MarkedLoop.loop, ClosedBall.val_mk, MarkedLoop.norm_loopCurve]
  have h0 : ‖(MarkedLoop.loop t).val‖ ^ 2 = 0 := by
    rw [MarkedDisc.norm_sq_eq, h.1, h.2]
    ring
  have hr := MarkedLoop.rad_pos (MarkedDisc.clamp t)
  rw [hn] at h0
  nlinarith

/-- The loop around the puncture, from the marked point `(-1, 0)` to itself, as a curve of the
punctured disc. -/
def loop (t : ℝ) : punctured :=
  ⟨MarkedLoop.loop t, loop_mem_punctured t⟩

/-- The vertical band of half-width `1` over the loop, from the height `h₀` to the height `h₁`,
is a boundary tangle of the punctured disc with both ends over the marked point, when the two
heights are further apart than the width of the band. -/
theorem isTangleParam_loop (h₀ h₁ : ℝ) (hh : 2 < |h₀ - h₁|) :
    IsTangleParam (𝓡∂ 2) ((puncturedOpens : Set punctured)ᶜ) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand loop (fun t => h₀ + (h₁ - h₀) * t) 1) :=
  isTangleParam_verticalBand_opens (V := punctured) (γ := loop) (γ₀ := MarkedLoop.loop)
    (fun _ _ => rfl) (MarkedLoop.isTangleParam_loop h₀ h₁ hh)

/-- The loop around the puncture, from the height `h₀` to the height `h₁`, as a tangle of the
punctured disc with its marked point. -/
def loopTangle (h₀ h₁ : ℝ) (hh : 2 < |h₀ - h₁|) :
    MarkedTangle (𝓡∂ 2) ((puncturedOpens : Set punctured)ᶜ) :=
  arcTangle (isTangleParam_loop h₀ h₁ hh) () ()

/-- The vertical band over the loop lies over the image of the lifted loop under the face map
of the folded triangle. -/
theorem verticalBand_loop_fst (η : ℝ → ℝ) (r : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    (((verticalBand loop η r (t, s)).1 : punctured) : ClosedBall 2) =
      (triangulation.faceMap () (MarkedLoop.lift t) : ClosedBall 2) :=
  MarkedLoop.verticalBand_loop_fst η r ht s

end PuncturedLoop

end Skein
