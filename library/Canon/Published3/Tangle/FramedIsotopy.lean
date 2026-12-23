/-
Isotopies of framed tangles as smooth families.
-/
import Canon.Tangle.FramedIsotopy

/-!
# Isotopies of framed tangles

A framed tangle is deformed through framed tangles: the curves and their framing move smoothly, and
the end points stay where they are.  Two framed tangles are isotopic with fixed end points
(`FramedTangleB.FixedEndIsotopic`) when such a deformation leads from a parametrisation of the first
to a parametrisation of the second.

## Main definitions

* `Published3.FramedTangle.IsIsotopy F`: the family `F` of framed tangles is an isotopy.
-/

namespace Published3.FramedTangle

/-- The family of framed tangles `F s`, for real `s`, is an **isotopy of framed tangles** with fixed
end points: all members lie in one box, the points of the tangle and the framing vectors at them
depend smoothly on `s` and the parameter of the curves jointly, and each end point stays at its
place.  As every member is a framed tangle, strands never meet and the framing stays transverse to
the strands during the deformation.

See more: cdm-vassiliev-book p.19
See more: cdm-vassiliev-book p.28
See more: cdm-vassiliev-book p.33
Convention: a smooth family of framed tangles, like the smooth families of knots on the first page, takes the place of an isotopy of the box that fixes its boundary; by isotopy extension these are the same. The family is indexed by all real numbers; components keep their numbers, so an end point belongs to the same arc at all times. -/
def IsIsotopy {a c : ℕ} (F : ℝ → FramedTangleB a c) : Prop :=
  FramedTangleB.IsSmoothFamily F ∧ TangleB.HasFixedEnds fun s => (F s).toTangleB

end Published3.FramedTangle
