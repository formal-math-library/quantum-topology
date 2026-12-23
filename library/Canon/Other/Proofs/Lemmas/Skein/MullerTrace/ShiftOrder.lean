import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryCircles
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftTangle

/-!
# A slid link in positive order

Landing places come along the edge in the order of decreasing slope, so heights in positive order
make the stated tangle of a slid link positively ordered.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.isPositivelyOrdered_shiftTangle`
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.MarkedSurface.ShiftBoxes

open Skein Skein.Shift

variable {S : MarkedSurface} (B : ShiftBoxes S)

/-- A slid link at heights in positive order is a positively ordered tangle. -/
theorem isPositivelyOrdered_shiftTangle
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} (H : IsShiftHeight B L h) :
    (B.shiftTangle L h H.toIsLinkHeight).toTangle.IsPositivelyOrdered := by
  intro p q hpq
  set i := arcOf L p.1
  set j := arcOf L q.1
  have hi : L.isArc i = true := arcOf_isArc L _
  have hj : L.isArc j = true := arcOf_isArc L _
  set x := B.slidePunctured L.toCurveDiagram i (endParam p.2)
  set y := B.slidePunctured L.toCurveDiagram j (endParam q.2)
  have hpq' : S.BoundaryPrecedes x.1 y.1 := by
    simp only [x, y, ← arcTime_eq]
    exact hpq
  set P : S.marked := ⟨_, L.isTransverse.end_mem_marked hi p.2⟩
  set Q : S.marked := ⟨_, L.isTransverse.end_mem_marked hj q.2⟩
  set u := endVelocity S (L.curve i) p.2
  set w := endVelocity S (L.curve j) q.2
  have hx : x.1 = B.edgePlace P u := B.slideCurve_end L.toCurveDiagram hi p.2
  have hy : y.1 = B.edgePlace Q w := B.slideCurve_end L.toCurveDiagram hj q.2
  have hPQ : P = Q := B.eq_of_sameBoundaryEdge hx hy (sameBoundaryEdge_of_boundaryPrecedes hpq')
  rw [← B.edgeChart_endSlope] at hx
  rw [← B.edgeChart_endSlope, ← hPQ] at hy
  have hxb := B.isBoundaryPoint_slide_end L hi p.2
  rw [arcTime_eq] at hxb
  have hmk : HasMarkedCircle x := hb _ ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hxb)
  rw [show x = B.edgeChart P (edgePoint _) from Subtype.ext hx,
    show y = B.edgeChart P (edgePoint _) from Subtype.ext hy] at hpq'
  rw [show x = B.edgeChart P (edgePoint _) from Subtype.ext hx] at hmk
  have hlt := ((B.isPositiveHalfPlaneChart_edgeChart P).boundaryPrecedes_iff hmk).1 hpq'
  have hc : L.curve j (endParam q.2) = L.curve i (endParam p.2) :=
    (congrArg Subtype.val hPQ).symm
  refine squash_strictMono ?_
  rw [arcTime_eq, arcTime_eq]
  refine H.end_order j hj q.2 i hi p.2 hc ?_
  show B.endCoord Q w < B.endCoord P u
  rw [← hPQ]
  exact shiftAngle_strictMono hlt

end Canon.MarkedSurface.ShiftBoxes

end
