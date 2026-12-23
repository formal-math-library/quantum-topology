/-
Framed tangles that are vertical near their ends.
-/
import Canon.Tangle.Framed

/-!
# Framed tangles with standard ends

Two framed tangles are composed by putting one on top of the other.  For this one asks that the arcs
arrive vertically at the two boundary planes, and that all framing vectors at the end points are the
same.  Every framed tangle can be brought into this form by an isotopy that fixes its end points.

## Main definitions

* `Published3.FramedTangle.HasStandardEnds T`: the framed tangle `T` has standard ends.
-/

open Set Topology

namespace Published3.FramedTangle

/-- The framed tangle `T` has **standard ends**: near its two end points every arc is perpendicular
to the planes at the bottom and at the top of the box, that is, it runs vertically there.  At the
end points themselves the framing vector is `(0, -1, 0)`, as for every framed tangle; this vector
points to the viewer of the tangle diagram.

See more: khovanov-functor-valued-tangles p.27
See more: le-murakami-universal-vk p.5
Convention: orthogonality to the boundary planes, which the second source asks at the end points only, is asked near them, as in the first. -/
def HasStandardEnds {a c : ℕ} (T : FramedTangleB a c) : Prop :=
  ∀ i, ∀ e ∈ ({0, 1} : Set ℝ), ∀ᶠ t in 𝓝[Icc 0 1] e,
    (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0

end Published3.FramedTangle
