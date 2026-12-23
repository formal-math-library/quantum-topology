/-
The open standard handlebodies.
-/
import Canon.Manifold3.Handlebody
import Mathlib.Topology.Sets.Opens

/-!
# The open standard handlebody

The standard handlebody of genus `g` is the product of a disc with `g` holes and the interval
`[0, 1]`. Its interior is an open subset of three-space, so a smooth oriented 3-manifold without
boundary and without corners. Framed links in a handlebody are pushed off the boundary, so that
skein modules and linking numbers of the handlebody are taken in this open manifold.

## Main definitions

* `Published2.Handlebody.openHandlebody g`: the open standard handlebody of genus `g`.
-/

namespace Published2.Handlebody

open TopologicalSpace

/-- The **open standard handlebody** of genus `g`: the interior of the standard handlebody
`D(g) × [0, 1]`, the product of the disc `D(g)` with `g` holes and the interval, as an open subset
of the three-space `ℂ × ℝ`. For `g = 0` it is an open ball up to homeomorphism, and for `g = 1` an
open solid torus.

See more: korinman-stated-skein-survey p.39
See more: korinman-stated-skein-survey p.38
See more: korinman-stated-skein-survey p.39
Convention: three-space is `ℂ × ℝ`, and the holes are those of `Manifold3.handlebody`. -/
noncomputable def openHandlebody (g : ℕ) : Opens (ℂ × ℝ) :=
  Opens.interior (Manifold3.handlebody g)

end Published2.Handlebody
