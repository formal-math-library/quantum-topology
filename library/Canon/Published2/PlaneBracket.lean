/-
The Kauffman bracket on the skein algebra of a planar surface.
-/
import Canon.Published2.KauffmanBracket.Space
import Canon.Skein.Algebra
import Canon.Skein.Functoriality

/-!
# The Kauffman bracket on the skein algebra of a planar surface

A framed link over a surface that is embedded in the plane is a framed link of `ℝ³`: the point at
the height `t` over the point with the coordinates `(a, b)` is `(a, b, t)`.  Its Kauffman bracket
defines a homomorphism of algebras from the Kauffman bracket skein algebra of the surface to the
ring of coefficients.  For the plane itself it is an isomorphism.

## Main definition

* `Published2.PlaneBracket.bracket o A f`: the Kauffman bracket on the skein algebra of a surface,
  for an embedding `f` in the plane.
-/

open scoped Manifold ContDiff
open Skein

namespace Published2.PlaneBracket

variable {R : Type*} [CommRing R] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- The **Kauffman bracket on the skein algebra of a planar surface**, at the unit `A` of the
commutative ring `R`.  Let `f` be an orientation-preserving embedding of the oriented surface `F` in
the plane.  The class of a framed link of the thickened surface `F × ℝ` is sent to the Kauffman
bracket of its image in `ℝ³` under the map `(p, t) ↦ (f₀(p), f₁(p), t)`.  This is a homomorphism of
algebras from the Kauffman bracket skein algebra of `F` to `R`.

See more: standard textbooks
Convention: the value at the empty link is 1 and at the trivial knot `-A ^ 2 - A⁻¹ ^ 2`; for the plane itself `f` is the identity; for a map `f` that is not an orientation-preserving embedding every value is zero. -/
noncomputable def bracket (o : Manifold.Orientation I F) (A : Rˣ) (f : F → EuclideanSpace ℝ (Fin 2)) :
    SkeinAlgebra o R A →ₗ[R] R :=
  KauffmanBracket.spaceBracket A ∘ₗ
    SkeinModule.map (thickenedOrientation o) (Manifold.Orientation.euclidean 3) R A
      fun p => (!₂[f p.1 0, f p.1 1, p.2] : EuclideanSpace ℝ (Fin 3))

end Published2.PlaneBracket
