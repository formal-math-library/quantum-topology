/-
Tests for the diagrams of the unknot with one crossing.
-/
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Published3.Diagram.CurlDiagram

/-!
# Tests for `Published3.curlDiagram`

* Each curl has one crossing, the origin, with the sign that its name says.
* The two curls are mirror images of each other and diagrams of the unknot.
-/

namespace Published3

namespace CurlDiagramSanity

open Diagram Real

/-- The curl has one crossing, the origin. -/
theorem crossings_curlDiagram (b : Bool) : (curlDiagram b).crossings = {0} := by
  ext p
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, s, t, rfl, h, hne⟩
    exact figureEightCurve_eq_zero (figureEightCurve_double_point h.symm hne).1
  · rintro rfl
    exact ⟨0, 0, 0, π, figureEightCurve_eq_zero sin_zero, figureEightCurve_eq_zero sin_pi,
      Example.not_sameParam_zero_pi 0 0⟩

/-- The curve runs through the crossing upwards to the right at `0` and upwards to the left at
`π`. -/
theorem deriv_curlDiagram (b : Bool) :
    deriv (curlDiagram b 0) 0 = !₂[1, 2] ∧ deriv (curlDiagram b 0) π = !₂[-1, 2] := by
  constructor <;> refine (deriv_figureEightCurve _).trans ?_ <;> simp

/-- **The sign of the crossing**: the writhe is `1` for the positive and `-1` for the negative
curl. -/
theorem writhe_curlDiagram : (curlDiagram true).writhe = 1 ∧ (curlDiagram false).writhe = -1 := by
  have h0 (b : Bool) : curlDiagram b 0 0 = 0 := figureEightCurve_eq_zero sin_zero
  have hπ (b : Bool) : curlDiagram b 0 π = 0 := figureEightCurve_eq_zero sin_pi
  constructor
  · rw [PlaneDiagram.writhe, crossings_curlDiagram, finsum_mem_singleton, ← h0 true]
    refine (curlDiagram true).localWrithe_eq_one ((h0 _).trans (hπ _).symm) ?_ ?_ ?_
    · exact cos_zero
    · show ¬ cos π = 1
      norm_num
    · rw [(deriv_curlDiagram _).1, (deriv_curlDiagram _).2]
      norm_num [planeDet]
  · rw [PlaneDiagram.writhe, crossings_curlDiagram, finsum_mem_singleton, ← hπ false]
    refine (curlDiagram false).localWrithe_eq_neg_one ((hπ _).trans (h0 _).symm) ?_ ?_ ?_
    · exact cos_pi
    · show ¬ cos 0 = -1
      norm_num
    · rw [(deriv_curlDiagram _).1, (deriv_curlDiagram _).2]
      norm_num [planeDet]

/-- The two curls are mirror images of each other. -/
theorem mirror_curlDiagram (b : Bool) : (curlDiagram b).mirror = curlDiagram !b := by
  refine PlaneDiagram.ext (fun _ _ => rfl) fun i t => ?_
  constructor
  · rintro ⟨⟨j, s, h, hne⟩, h'⟩
    rcases (figureEightCurve_double_point h hne).2.2.2 with h1 | h1 <;> cases b
    · exact h1
    · exact absurd h1 h'
    · exact absurd h1 h'
    · exact h1
  · intro h
    refine ⟨(curlDiagram !b).isOver_crossing h, fun h' => ?_⟩
    have h1 : (if (!b) = true then (1 : ℝ) else -1) = if b = true then 1 else -1 := h.symm.trans h'
    cases b <;> norm_num at h1

/-- The curls are diagrams of the unknot. -/
theorem isDiagramOf_curlDiagram (b : Bool) : (curlDiagram b).IsDiagramOf Knot.unknot :=
  (curlDiagram b).isDiagramOf_unknot_of_crossingNumber_le_two (by
    rw [PlaneDiagram.crossingNumber, crossings_curlDiagram, Set.ncard_singleton]
    norm_num)

/-- The positive curl is the kink `t ↦ (sin t, sin t cos t)` with its height doubled. -/
theorem curlDiagram_true_eq_kinkPlane (i : Fin 1) (t : ℝ) :
    curlDiagram true i t = !₂[Example.kinkPlane i t 0, 2 * Example.kinkPlane i t 1] ∧
      ((curlDiagram true).IsOver i t ↔ Example.kinkPlane.IsOver i t) := by
  refine ⟨?_, Iff.rfl⟩
  ext j
  fin_cases j
  · rfl
  · show sin (2 * t) = 2 * (sin t * cos t)
    rw [sin_two_mul, mul_assoc]

end CurlDiagramSanity

end Published3
