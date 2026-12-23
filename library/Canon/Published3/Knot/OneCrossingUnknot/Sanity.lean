/-
Tests for the one-crossing unknot.
-/
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Published3.Knot.OneCrossingUnknot

/-!
# Tests for the one-crossing unknot

The curve in coordinates; it is an unknot; and its diagram has exactly one crossing, of the given
sign.
-/

namespace Published3

namespace OneCrossingUnknotSanity

open Diagram

/-- The points of the curve. -/
theorem oneCrossingUnknot_apply (b : Bool) (i : Fin 1) (t : ℝ) :
    oneCrossingUnknot b i t =
      !₂[Real.cos t, Real.sin (2 * t), if b then Real.sin t else -Real.sin t] := by
  cases b <;> rfl

/-- Both curves are unknots: the crossing can be undone. -/
theorem isUnknot_oneCrossingUnknot (b : Bool) : (oneCrossingUnknot b).IsUnknot := by
  cases b
  · have h := Knot.curl_isotopic_unknot.mirror
    rwa [Knot.mirror_unknot_eq] at h
  · exact Knot.curl_isotopic_unknot

/-- The crossing of the figure eight on which the curve lies higher at the parameter `π / 2` than at
the parameter `-π / 2` is positive. -/
theorem localWrithe_curlDiagram : Knot.curlDiagram.localWrithe 0 = 1 := by
  have hP : Knot.curlDiagram.IsProjectionOf Knot.curl := PlaneDiagram.isProjectionOf_ofLink ..
  have hd : ∀ t, deriv (Knot.curlDiagram 0) t = !₂[-Real.sin t, 2 * Real.cos (2 * t)] := fun t => by
    rw [← Knot.vertProj_deriv_curl 0 t]
    exact deriv_vertProj_comp ((Knot.curl.contDiff 0).differentiable (by simp) t)
  have e : 2 * (Real.pi / 2) = Real.pi := by ring
  have h0 : ∀ t, t = Real.pi / 2 ∨ t = -(Real.pi / 2) → Knot.curlDiagram 0 t = 0 := by
    rintro t (rfl | rfl) <;> rw [hP.1, Knot.vertProj_curl] <;> ext k <;> fin_cases k <;> simp [e]
  have hne : ¬ SameParam (0 : Fin 1) 0 (Real.pi / 2) (-(Real.pi / 2)) := by
    intro h
    have h1 := PlaneDiagram.link_apply_eq_of_sameParam Knot.curl h
    have h2 : (1 : ℝ) = -1 := by
      simpa [Knot.curl_apply, Knot.curlCurve] using congrFun (congrArg WithLp.ofLp h1) 2
    norm_num at h2
  have heq := (h0 _ (Or.inl rfl)).trans (h0 _ (Or.inr rfl)).symm
  have ho : Knot.curlDiagram.IsOver 0 (Real.pi / 2) :=
    (hP.2 _ _ _ _ heq hne).2 (by simp [Knot.curl_apply, Knot.curlCurve])
  rw [← h0 _ (Or.inl rfl)]
  refine Knot.curlDiagram.localWrithe_eq_one heq ho
    ((Knot.curlDiagram.isOver_xor heq hne).1 ho) ?_
  rw [hd, hd]
  simp [planeDet, e]

/-- Seen from above the curve is a diagram with exactly one crossing, which is positive or negative
as the argument says. -/
theorem exists_isProjectionOf_oneCrossingUnknot (b : Bool) :
    ∃ D : PlaneDiagram 1, D.IsProjectionOf (oneCrossingUnknot b) ∧ D.crossingNumber = 1 ∧
      ∀ p ∈ D.crossings, D.localWrithe p = if b then 1 else -1 := by
  have h : Knot.curlDiagram.IsProjectionOf Knot.curl := PlaneDiagram.isProjectionOf_ofLink ..
  cases b
  · refine ⟨Knot.curlDiagram.mirror, h.mirror, Knot.crossingNumber_curlDiagram, fun p hp => ?_⟩
    rw [PlaneDiagram.crossings_mirror, Knot.crossings_curlDiagram] at hp
    rw [PlaneDiagram.localWrithe_mirror, hp, localWrithe_curlDiagram]
    rfl
  · refine ⟨Knot.curlDiagram, h, Knot.crossingNumber_curlDiagram, fun p hp => ?_⟩
    rw [Knot.crossings_curlDiagram] at hp
    rw [hp, localWrithe_curlDiagram]
    rfl

end OneCrossingUnknotSanity

end Published3
