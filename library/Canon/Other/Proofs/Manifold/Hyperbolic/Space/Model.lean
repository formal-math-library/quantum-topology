import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The upper half-space

The points `(z, t)`, `z ∈ ℂ`, `0 < t`, of the upper half-space model of hyperbolic three-space,
with their Euclidean coordinates and topology.
-/

noncomputable section

namespace Canon

/-- The upper half-space `ℂ × (0, ∞)` of three-space: a complex number (the horizontal coordinate)
together with a positive height. These are the points of the upper half-space model of hyperbolic
three-space.

-/
@[ext]
structure UpperHalfSpace3 where
  /-- The horizontal coordinate. -/
  base : ℂ
  /-- The height above the boundary plane. -/
  height : ℝ
  height_pos : 0 < height

namespace UpperHalfSpace3

variable (p : UpperHalfSpace3)

/-- The Euclidean coordinates `(Re z, Im z, t)` of a point `(z, t)`. -/
def toEuclidean : EuclideanSpace ℝ (Fin 3) := !₂[p.base.re, p.base.im, p.height]

/-- The origin `(0, 1)` of the model. -/
instance : Inhabited UpperHalfSpace3 := ⟨⟨0, 1, by norm_num⟩⟩

/-- The topology of the Euclidean upper half-space. -/
instance : TopologicalSpace UpperHalfSpace3 := TopologicalSpace.induced toEuclidean inferInstance

end UpperHalfSpace3

end Canon
