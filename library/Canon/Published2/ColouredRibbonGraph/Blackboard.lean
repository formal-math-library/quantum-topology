/-
The blackboard framing of coloured ribbon graphs.
-/
import Canon.RibbonGraph.Diagram

/-!
# Blackboard framed ribbon graphs

A ribbon graph that is drawn in a plane by its core lines has the blackboard framing when its bands
lie flat in the drawing, with their front side towards the viewer.

## Main definitions

* `Published2.ColouredRibbonGraph.IsBlackboardFramed d T`: the ribbons of `T` have the blackboard
  framing, seen from the direction `d`.
-/

universe v u

namespace Published2.ColouredRibbonGraph

open CategoryTheory

/-- The coloured ribbon graph of space with figure `T` has the **blackboard framing** of its
projection along the vector `d`, which points out of the page towards the viewer: at every point of
a ribbon or annulus the normal vector on the front side of the band is a positive multiple of `d`,
up to a multiple of the tangent vector of the core.

See more: douglas-quantum-traces-sl p.55
See more: frs-tft-construction-rcft p.22
Convention: framings are normals of the bands and count up to multiples of the tangent vector; coupons are not restricted. -/
def IsBlackboardFramed {C : Type u} [Category.{v} C] (d : ℝ × ℝ × ℝ) (T : RibbonGraphB.Figure C) :
    Prop :=
  ∀ z ∈ T.1, ∃ a > (0 : ℝ), ∃ b : ℝ, z.2.2.1 = a • d + b • z.2.1

end Published2.ColouredRibbonGraph
