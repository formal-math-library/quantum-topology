/-
Horoballs of hyperbolic 3-space.
-/
import Canon.Hyperbolic.UpperHalfSpace

/-!
# Horoballs of hyperbolic 3-space

The horospheres about the point at infinity of the upper half-space are the horizontal planes, and
an isometry carries them to the horospheres about the image of this point. A horoball is the region
that a horosphere bounds.

## Main definition

* `Published3.Hyperbolic.horoball g T`: the open horoball about the image of the point at infinity
  under the isometry `g`, in the coordinate `g` the region above the height `T`.
-/

namespace Published3.Hyperbolic

open _root_.Hyperbolic

/-- The open **horoball** of height `T` in the coordinate `g`, where `g` is an isometry of
hyperbolic 3-space: the image under `g` of the points of the upper half-space above the horizontal
plane at the height `T`. It is bounded by a horosphere about the image of the point at infinity
under `g`.

See more: purcell-hyperbolic-knot-theory p.51
See more: thurston-gt3m-notes p.49
See more: standard textbooks
Convention: the height `T` is positive; otherwise the set is the whole space. The bounding horosphere is left out. -/
def horoball (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (T : ℝ) : Set UpperHalfSpace :=
  g '' {p | T < p.t}

end Published3.Hyperbolic
