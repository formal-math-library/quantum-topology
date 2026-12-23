import Canon.Knot.Stereographic
import Canon.Surface.Basic

/-!
# The standard surface of genus `g` in the 3-sphere

The standard Heegaard splitting of genus `g` of the 3-sphere is made with this surface.
-/

namespace Published2.SurfaceInSphere

/-- The **standard embedding of the closed surface of genus `g` into the 3-sphere**. The standard
surface of genus `g` lies in `ℝ³`, where it is the boundary of a standard handlebody of genus `g`,
a thickened disc with `g` holes in a plane; and `ℝ³` is the 3-sphere without a point. Each hole is
filled by a disc on the other side of the surface.

See more: standard notion (F. Waldhausen, Heegaard-Zerlegungen der 3-Sphäre, Topology 7 (1968), 195-203)
Convention: the surface is `Surface.standard g`, the 3-sphere is the unit sphere of `ℝ⁴`, and `ℝ³` lies in it by the inverse stereographic projection from `(0, 0, 0, 1)`. -/
noncomputable def standard (g : ℕ) (x : Surface.standard g) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.stereoInv x

end Published2.SurfaceInSphere
