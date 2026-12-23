/-
The reflection of the Kauffman bracket skein algebra of a surface.
-/
import Canon.Lemmas.Skein.ModuleCoeffChange
import Canon.Skein.Algebra
import Canon.Skein.Functoriality

/-!
# The reflection of a skein algebra

The reflection of a thickened surface that reverses the heights exchanges the over- and the
undercrossing strand of every crossing, hence the two smoothings, whose weights in the skein
relation are the parameter and its inverse. So the map that sends every framed link to its mirror
image respects the skein relations when at the same time the coefficients are changed by a ring
homomorphism that exchanges the parameter and its inverse. Over the complex numbers, at a parameter
of absolute value one, this homomorphism is the complex conjugation, and the reflection is
antilinear.

## Main definitions

* `Published2.SkeinAlgebra.reflection o σ hσ`: the reflection, a semilinear map of the skein algebra
  to itself.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2

namespace SkeinAlgebra

open Skein

/-- The *reflection* of the Kauffman bracket skein algebra of the oriented surface `F` over the
commutative ring `R` at the unit `A`, also called its bar involution. Here `σ` is a ring
homomorphism from `R` to `R` that sends `A⁻¹` to `A`, for example the complex conjugation when `A`
is a complex number of absolute value `1`. The reflection sends a combination `∑ c_i [γ_i]` of the
classes of framed links `γ_i` in the thickened surface `F × ℝ` to `∑ σ (c_i) [S γ_i]`, where
`S (x, h) = (x, -h)`.

When `σ` is an involution, so is the reflection. It reverses the order of products.

See more: charles-marche-multicurves p.6 ; le-quantum-teichmuller-trace-map p.11 ; entries p.6937
Convention: the reflection is defined on the skein algebra of framed links without ends; the thickened surface is `F × ℝ`, with the reflection in the surface of height `0`; `F` is any oriented manifold, a surface in dimension two. -/
def reflection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
    [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] (o : Manifold.Orientation I F) {R : Type*}
    [CommRing R] {A : Rˣ} (σ : R →+* R) (hσ : σ ((A⁻¹ : Rˣ) : R) = A) :
    SkeinAlgebra o R A →ₛₗ[σ] SkeinAlgebra o R A :=
  ((skeinSubmodule (-thickenedOrientation o) R A).mapQ (skeinSubmodule (thickenedOrientation o) R A)
      (Finsupp.mapRange.linearMap σ.toSemilinearMap)
      (SkeinModule.skeinSubmodule_neg_le_comap_mapRange (thickenedOrientation o) σ hσ)).comp
    (SkeinModule.map (thickenedOrientation o) (-thickenedOrientation o) R A (Prod.map id Neg.neg))

end SkeinAlgebra

end Published2
