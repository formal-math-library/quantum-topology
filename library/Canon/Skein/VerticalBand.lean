/-
Vertical bands over curves in a thickened surface.
-/
import Mathlib.Data.Real.Basic

/-!
# Vertical bands

A framed link in a thickened surface `F × ℝ` is recorded by a band.  When the projection of the
link to `F` is an immersed curve, the link has a preferred framing, the vertical one: the band
runs along the `ℝ` factor.  This file gives the parametrised band of that framing, an auxiliary
map used to write down vertically framed curves, arcs and links.

## Main definition

* `Skein.verticalBand γ h r`: the vertical band of the curve `t ↦ (γ t, h t)` in `F × ℝ`.
-/

namespace Skein

/-- The vertical band of the curve `t ↦ (γ t, h t)` in the thickened surface `F × ℝ`, as a map of
the plane: the point `(t, s)` is sent to `(γ t, h t + r * s)`.  Here `γ` is the projection of the
curve to `F` and `h` its height.  For fixed `t` the points of the band lie on the vertical line
over `γ t`, and for `r > 0` the height increases with `s`: the band then records the framing of
the curve that is everywhere parallel to the `ℝ` factor and points upwards, with the curve itself
at `s = 0`.  For `r < 0` the band parameter points downwards, and for `r = 0` the band collapses
onto the curve.  No condition is imposed on `γ` and `h`. -/
def verticalBand {F : Type*} (γ : ℝ → F) (h : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) : F × ℝ :=
  (γ p.1, h p.1 + r * p.2)

end Skein
