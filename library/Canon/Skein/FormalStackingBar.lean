/-
The stacking product and the bar involution of the Kauffman bracket skein module of a thickened
surface over formal power series, at the parameter `-exp (i ħ / 4)`.
-/
import Canon.Skein.Algebra
import Canon.Skein.FormalParameter
import Canon.Skein.Functoriality
import Canon.Lemmas.Skein.FormalParameterConj
import Canon.Lemmas.Skein.ModuleCoeffChange

/-!
# The stacking product and the bar involution over formal power series

Let `F` be an oriented surface and `K` the Kauffman bracket skein module of the thickened surface
over the ring `ℂ[[ħ]]` of formal power series at the parameter `A = -exp (i ħ / 4)`
(`Skein.formalParameter`).  It carries two operations.

* The stacking product: the class of a framed link `γ` times the class of a framed link `δ` is
  the class of `γ` put above `δ`.
* The bar involution: a combination `∑ c_i [γ_i]` of classes of framed links goes to
  `∑ c̄_i [S γ_i]`, where `c̄` is the series `c` with conjugated coefficients and `S` is the
  reflection of the thickened surface that reverses the heights.  The reflection reverses the
  orientation, so that it exchanges the two smoothings of a crossing, and the conjugation
  exchanges `A` and `A⁻¹`: together they respect the skein relations.

The bar involution is antilinear and reverses the order of products.

## Main definitions

* `Skein.SkeinAlgebra.formalStackingBar o`: the pair of the stacking product and the bar
  involution of `K`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

/-- The conjugation of formal power series with complex coefficients: every coefficient is
replaced by its complex conjugate, and the variable `ħ` is kept. -/
def formalStackingBar.conj : PowerSeries ℂ →+* PowerSeries ℂ :=
  PowerSeries.map (starRingEnd ℂ)

/-- The conjugation of formal power series sends the inverse of the parameter `-exp (i ħ / 4)` to
the parameter. -/
theorem formalStackingBar.conj_formalParameter_inv :
    formalStackingBar.conj ((formalParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
      (formalParameter : PowerSeries ℂ) :=
  FormalConj.map_formalParameter_inv

/-- The bar map of the skein module of the thickened surface `F × ℝ` over `ℂ[[ħ]]` at the
parameter `-exp (i ħ / 4)`: first the map of skein modules induced by the reflection
`(x, h) ↦ (x, -h)`, which is an orientation preserving map from the thickened surface to the
thickened surface with the reversed orientation and sends the class of a framed link to the class
of its image; then the map that conjugates every coefficient of a combination of classes of
framed links, from the skein module of the thickened surface with the reversed orientation to
the skein module of the thickened surface, keeping the framed links. -/
def formalStackingBar.bar [T2Space F] (o : Manifold.Orientation I F) :
    SkeinAlgebra o (PowerSeries ℂ) formalParameter →ₛₗ[formalStackingBar.conj]
      SkeinAlgebra o (PowerSeries ℂ) formalParameter :=
  ((skeinSubmodule (-thickenedOrientation o) (PowerSeries ℂ) formalParameter).mapQ
      (skeinSubmodule (thickenedOrientation o) (PowerSeries ℂ) formalParameter)
      (Finsupp.mapRange.linearMap formalStackingBar.conj.toSemilinearMap)
      (SkeinModule.skeinSubmodule_neg_le_comap_mapRange (thickenedOrientation o)
        formalStackingBar.conj formalStackingBar.conj_formalParameter_inv)).comp
    (SkeinModule.map (thickenedOrientation o) (-thickenedOrientation o) (PowerSeries ℂ)
      formalParameter (Prod.map id Neg.neg))

/-- The **stacking product** and the **bar involution** of the Kauffman bracket skein module
`K(F × ℝ, -exp (i ħ / 4))` of the thickening of the oriented surface `F`, over the ring `ℂ[[ħ]]`
of formal power series with complex coefficients.

The first component is the stacking product, a bilinear map over `ℂ[[ħ]]`: it sends the classes
of two framed links `γ` and `δ` to the class of the framed link made of `γ` above `δ`, a copy of
`γ` at positive heights together with a copy of `δ` at negative heights.

The second component is the bar involution `f ↦ f̄`: it sends a combination `∑ c_i [γ_i]` of
classes of framed links, with coefficients `c_i` in `ℂ[[ħ]]`, to `∑ c̄_i [S γ_i]`, where `c̄` is
the series `c` with every coefficient replaced by its complex conjugate, the variable `ħ` being
kept, and `S γ` is the image of `γ` under the reflection `S (x, h) = (x, -h)` of the thickened
surface.  It is additive and satisfies `(c • f)‾ = c̄ • f̄`.

The two operations satisfy `(f * g)‾ = ḡ * f̄`.

See more: charles-marche-multicurves p.6
See more: charles-marche-multicurves p.5
Convention: the thickened surface is `F × ℝ`, not the product with the closed unit interval: `γ * δ` has `γ` at positive and `δ` at negative heights, and `S (x, h) = (x, -h)` replaces `(x, 1 - h)`; `F` is any oriented manifold, a surface in dimension two, compact or not. -/
def formalStackingBar [T2Space F] (o : Manifold.Orientation I F) :
    (SkeinAlgebra o (PowerSeries ℂ) formalParameter →ₗ[PowerSeries ℂ]
        SkeinAlgebra o (PowerSeries ℂ) formalParameter →ₗ[PowerSeries ℂ]
        SkeinAlgebra o (PowerSeries ℂ) formalParameter) ×
      (SkeinAlgebra o (PowerSeries ℂ) formalParameter →ₛₗ[formalStackingBar.conj]
        SkeinAlgebra o (PowerSeries ℂ) formalParameter) :=
  (mul o (PowerSeries ℂ) formalParameter, formalStackingBar.bar o)

end SkeinAlgebra

end Skein
