/-
Closing a skein in a thickened surface up around a circle.
-/
import Canon.Skein.Algebra
import Canon.Skein.Functoriality
import Canon.Surface.Torus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The closure of a skein in a thickened surface

If the bottom and the top of a thickened surface `F × I` are identified, the product of `F` and a
circle arises. A skein in the thickened surface becomes a skein in this product. This is the map
whose composite with the invariant of a topological quantum field theory is the trace of the
operator of the skein.

## Main definitions

* `Published2.SkeinClosure.closure`: the linear map from the skein algebra of `F` to the skein
  module of `F × S¹`.
-/

open scoped Manifold ContDiff

namespace Published2.SkeinClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- The **closure** of skeins in a thickened surface: the linear map from the Kauffman bracket skein
algebra of the oriented surface `F` to the skein module of `F × S¹` that is induced by the
embedding of `F × ℝ` as the complement of a fibre, `(x, t) ↦ (x, exp (2 i arctan t))`.

See more: standard textbooks
Convention: the circle is oriented counterclockwise and is the second factor; the thickened surface is the product with the whole line, which runs once around the circle. -/
noncomputable def closure (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) :
    Skein.SkeinAlgebra o R A →ₗ[R] Skein.SkeinModule (o.prod Surface.circleOrientation) R A :=
  Skein.SkeinModule.map (Skein.thickenedOrientation o) (o.prod Surface.circleOrientation) R A
    (Prod.map id fun t : ℝ ↦ Circle.exp (2 * Real.arctan t))

end Published2.SkeinClosure
