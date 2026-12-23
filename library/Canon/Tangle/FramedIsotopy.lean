/-
Isotopy of framed tangles, after Le–Murakami, The universal Vassiliev–Kontsevich invariant for
framed oriented links, §3, in the three forms that `Canon.Tangle.Isotopy` has for tangles: with
fixed end points, with fixed end points after a rescaling of the box, and with end points that
may slide along the top and bottom lines.

Main declarations: `FramedTangleB.FixedEndIsotopic`, `FramedTangleB.IsotopicB` and
`FramedTangleB.FreeEndIsotopic`.
-/
import Canon.Tangle.Framed
import Canon.Tangle.Isotopy

open Set
open scoped ContDiff

namespace FramedTangleB

variable {a c : ℕ}

/-- `T.IsReparam T'` says that `T` and `T'` are the same framed oriented tangle in two
parametrisations: `T'` is obtained from `T` by an orientation-preserving change of
parametrisation of the underlying tangle, and the framing vector of `T'` at each parameter is the
framing vector of `T` at the corresponding parameter. -/
def IsReparam (T T' : FramedTangleB a c) : Prop :=
  ∃ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c)) (φ : Fin a → ℝ → ℝ) (ψ : Fin c → ℝ → ℝ),
    T.toTangleB.IsReparamVia T'.toTangleB σ τ φ ψ ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arcFrame (σ i) t = T.arcFrame i (φ i t)) ∧
    ∀ j t, T'.circleFrame (τ j) t = T.circleFrame j (ψ j t)

/-- A smooth one-parameter family of framed tangles `F s`, `s ∈ ℝ`: the underlying tangles form
a smooth family, and the framing vectors are jointly smooth in the parameter `s` of the family
and the parameter `t` of the curve. -/
def IsSmoothFamily (F : ℝ → FramedTangleB a c) : Prop :=
  TangleB.IsSmoothFamily (fun s => (F s).toTangleB) ∧
  (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arcFrame i p.2) ∧
  ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circleFrame j p.2

/-- Two framed tangles in the same box are fixed-end isotopic when, up to orientation-preserving
changes of parametrisation, the first can be deformed into the second through a smooth
one-parameter family of framed tangles whose end points stay fixed. Both the curves and the
framing vectors move smoothly, and every member of the family is a framed tangle, so the framing
stays nowhere tangent and keeps the value `(0, -1, 0)` at the end points.

This is the first of the two relations that the book defines on tangles, read for framed tangles.
It involves no rescaling: it only relates framed tangles of the same width and the same height.
The second relation of the book, under which two tangles are isotopic, or equivalent, once the
box of one of them has been rescaled, is `FramedTangleB.IsotopicB`; the relation in which the end
points may move along the top and bottom lines is `FramedTangleB.FreeEndIsotopic`. The family is
indexed by all of `ℝ` and runs from parameter 0 to parameter 1.

See more: cdm-vassiliev-book p.28
See more: cdm-vassiliev-book p.33
Convention: this is the book's first relation, fixed-end isotopic, between framed tangles in one box, with no rescaling; its second relation, which first rescales a box, is FramedTangle.Isotopic. The isotopy of the box, carrying the framing, is presented as a smooth family with fixed end points.
-/
def FixedEndIsotopic (T T' : FramedTangleB a c) : Prop :=
  ∃ F : ℝ → FramedTangleB a c, IsSmoothFamily F ∧
    TangleB.HasFixedEnds (fun s => (F s).toTangleB) ∧ T.IsReparam (F 0) ∧ (F 1).IsReparam T'

/-- `T.IsRescaling T'` says that `T'` is the image of the framed tangle `T` under a rescaling of
boxes `(x, y, z) ↦ (f x, y, g z)`, where `f` and `g` are increasing diffeomorphisms of `ℝ` that
fix `0` and carry the width and the height of `T` to those of `T'`: the underlying tangle of `T'`
is the image of that of `T`, and the framing vectors of `T'` are the images `(f' (x) u, v, g' (z) w)`
of the framing vectors `(u, v, w)` of `T` under the differential of the rescaling at the point
`(x, y, z)` where they are attached. -/
def IsRescaling (T T' : FramedTangleB a c) : Prop :=
  ∃ f g : ℝ → ℝ, T.toTangleB.IsRescalingVia T'.toTangleB f g ∧
    (∀ i t, T'.arcFrame i t =
      (deriv f (T.arc i t).1 * (T.arcFrame i t).1, (T.arcFrame i t).2.1,
        deriv g (T.arc i t).2.2 * (T.arcFrame i t).2.2)) ∧
    ∀ j t, T'.circleFrame j t =
      (deriv f (T.circle j t).1 * (T.circleFrame j t).1, (T.circleFrame j t).2.1,
        deriv g (T.circle j t).2.2 * (T.circleFrame j t).2.2)

/-- Two framed tangles are isotopic, or equivalent, when they become fixed-end isotopic after a
rescaling `(x, y, z) ↦ (f x, y, g z)` of the box of the first, with `f` and `g` smooth of
positive derivative; the rescaling carries the framing along by its differential. This is the
second of the two relations that the book defines on tangles, read for framed tangles; it
relates framed tangles in boxes of any sizes.

See more: cdm-vassiliev-book p.28
See more: cdm-vassiliev-book p.33
Convention: a rescaling of a box is the restriction of `(x, y, z) ↦ (f x, y, g z)` with `f`, `g` increasing diffeomorphisms of `ℝ`, so smooth with positive derivative, and it acts on framing vectors by its differential.
-/
def IsotopicB (T T' : FramedTangleB a c) : Prop :=
  ∃ T₁ : FramedTangleB a c, T.IsRescaling T₁ ∧ T₁.FixedEndIsotopic T'

/-- Two framed tangles are isotopic with free ends when, after a rescaling of the box of the
first and up to orientation-preserving changes of parametrisation, it can be deformed into the
second through a smooth one-parameter family of framed tangles. The end points may move during
the deformation; as every member of the family is a framed tangle, they stay on the lines
`y = 0` of the top and bottom faces and never meet, and the framing vector at each of them stays
`(0, -1, 0)`.

See more: le-murakami-universal-vk p.5
See more: egno-tensor-categories p.46
See more: egno-tensor-categories p.233
Convention: framed tangles between two planes are read as framed tangles in a box, and boxes of different sizes are compared after a rescaling `(x, y, z) ↦ (f x, y, g z)`; a deformation is a smooth family indexed by `ℝ`, run from 0 to 1.
-/
def FreeEndIsotopic (T T' : FramedTangleB a c) : Prop :=
  ∃ T₁ : FramedTangleB a c, T.IsRescaling T₁ ∧
    ∃ F : ℝ → FramedTangleB a c, IsSmoothFamily F ∧ T₁.IsReparam (F 0) ∧ (F 1).IsReparam T'

end FramedTangleB
