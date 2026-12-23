/-
Skein algebras of Kauffman bracket type for oriented surfaces, bundled as algebras over the ring
of coefficients.
-/
import Canon.Skein.Algebra
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# Skein algebras of surfaces as bundled algebras

Take a surface `F` with an orientation, a commutative ring `k` of coefficients and a unit `A` of
`k`.  Framed links of the thickened surface, taken up to isotopy and modulo the crossing relation
and the trivial loop relation, form a `k`-module, and stacking one link above another makes it
an algebra: the skein algebra `S_A(F)` of Kauffman bracket type.  The module is
`Skein.SkeinModule` of the thickened surface and the product is `Skein.SkeinAlgebra.mul`; here the
two are put together as one object of Mathlib's category of `k`-algebras.

## Main definitions

* `Skein.KauffmanBracketSkeinAlgebra o k A`: the skein algebra of the surface, an algebra over
  `k`.
* `Skein.KauffmanBracketSkeinAlgebra.mk o k A L`: the class `[L]` of a framed link `L` of the
  thickened surface.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The **Kauffman bracket skein algebra** `S_A(F)` of the oriented surface `F` over the
commutative ring `k` at the unit `A`.  Its underlying `k`-module is the free module on the
isotopy classes of framed links of the thickened surface `F × ℝ`, divided by the submodule
spanned by the crossing relations `L - A L₀ - A⁻¹ L∞`, one for each skein triple, and the trivial
loop relations `L ⊔ O + (A² + A⁻²) L`, one for each framed link `L` and each union of `L` with a
trivial framed knot `O`.  Its product is stacking: the class of `L₁` times the class of `L₂` is
the class of the framed link made of `L₁` above `L₂`, extended bilinearly.  Its unit is the class
of the empty link.

See more: korinman-stated-skein-survey p.2
See more: bonahon-wong-representations-I p.6
Convention: the thickened surface is the product of the surface with the whole real line, in place of the interval `(0, 1)`, and is oriented with the surface first and the line upwards; the first factor of a product lies above the second; the surface is any oriented smooth manifold in Mathlib's sense, compact or not, and framed links lie in the interior of its thickening, in which crossing and trivial loop relations exist only when it has dimension three; the algebra is bundled as an object of Mathlib's category of `k`-algebras. -/
def KauffmanBracketSkeinAlgebra [T2Space F] (o : Manifold.Orientation I F) (k : Type*)
    [CommRing k] (A : kˣ) : AlgCat k :=
  AlgCat.of k (SkeinModule (thickenedOrientation o) k A)

/-- The class `[L]` of a framed link `L` of the thickened surface in the Kauffman bracket skein
algebra. -/
def KauffmanBracketSkeinAlgebra.mk [T2Space F] (o : Manifold.Orientation I F) (k : Type*)
    [CommRing k] (A : kˣ) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : KauffmanBracketSkeinAlgebra o k A :=
  SkeinModule.mk (thickenedOrientation o) k A L

end Skein
