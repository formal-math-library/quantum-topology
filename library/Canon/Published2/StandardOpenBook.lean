import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The standard open book of the three-sphere

The three-sphere is `ℝ³` with a point at infinity. Its standard open book has the unit circle of the
horizontal plane as binding. The pages are the spherical caps that this circle bounds, among them
the flat unit disc and the rest of the horizontal plane with the point at infinity.
-/

open Complex Metric
open scoped OnePoint

namespace Published2.StandardOpenBook

/-- The **page** of angle `θ` of the standard open book of `ℝ³ ∪ {∞}`, with its boundary, the unit
circle of the horizontal plane: the points `x` for which `(1 - |x|²) + 2 x₂ i` is a non-negative
multiple of `θ`. The point at infinity lies in the page of angle `-1`.

See more: J. B. Etnyre, Lectures on open book decompositions and contact structures, Section 2
Convention: angles are points of the unit circle; the flat unit disc has angle `1` and the upper half of the unit sphere has angle `i`. -/
def page (θ : Circle) : Set (OnePoint (EuclideanSpace ℝ (Fin 3))) :=
  {x | ∃ r : ℝ, 0 ≤ r ∧ x.elim (-1) (fun x ↦ ⟨1 - ‖x‖ ^ 2, 2 * x 2⟩) = r * (θ : ℂ)}

/-- The **parametrisation of the page** of angle `θ` of the standard open book, by the flat unit
disc: the rotation of `ℝ³ ∪ {∞}` about the unit circle, a Möbius transformation, that carries the
flat unit disc onto this page.

See more: standard textbooks
Convention: the disc is the closed unit disc of the complex plane, which is the horizontal plane; the formula means nothing outside of it. -/
noncomputable def pagePoint (θ : Circle) (w : ℂ) : OnePoint (EuclideanSpace ℝ (Fin 3)) :=
  let s : ℝ := 1 + ‖w‖ ^ 2 + (θ : ℂ).re * (1 - ‖w‖ ^ 2)
  if s = 0 then ∞ else ↑(s⁻¹ • !₂[2 * w.re, 2 * w.im, (θ : ℂ).im * (1 - ‖w‖ ^ 2)])

end Published2.StandardOpenBook
