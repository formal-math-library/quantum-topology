/-
The blackboard framing of one component of a framed link in Euclidean 3-space.
-/
import Canon.Export.CGP.FramingHomotopy

/-!
# The blackboard framing of one component

The picture of a link seen from above gives every component a framing, the blackboard framing.  A
framed link may carry it, up to homotopy, along some of its components and not along others.

## Main definitions

* `Published3.IsBlackboardAt L i`: the framing of the component `i` of the framed link `L` in `ℝ³`
  is homotopic to the blackboard framing of this component.
-/

namespace Published3

/-- The framing of the component `i` of the framed link `L` in `ℝ³` is the blackboard framing of
this component up to homotopy.  The link is projected along the third coordinate axis, and the
blackboard framing is represented by the constant field `(0, 0, 1)` along the component: the field
of `L` can be deformed into it through fields that are nowhere tangent to the component, while the
component itself does not move.  So the component has no vertical tangent line, and its picture is
an immersed curve.  Nothing is asked of the other components.

See more: cdm-vassiliev-book p.32
See more: le-murakami-universal-vk p.6
Convention: the blackboard field is the vertical unit vector, as in `Knot.FramedLink.IsBlackboard`; a field parallel to the plane of projection and perpendicular to the component is homotopic to it. -/
def IsBlackboardAt {n : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) : Prop :=
  Export.IsHomotopicThroughFramings (L.toFun i) (L.framing i) fun _ => EuclideanSpace.single 2 1

end Published3
