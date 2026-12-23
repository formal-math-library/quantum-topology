import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.ClassicalLanglands.Picard.LineBundle

/-!
# Square roots of the canonical bundle

A square root of the canonical bundle `ω` of a smooth curve is a line bundle `L` with an isomorphism
`L ⊗ L ≅ ω`. The constructions of the geometric Langlands programme start from a curve with a chosen
one.

## Main definition

* `SatakeTheory.CanonicalSquareRoot f`: a square root of the canonical bundle of the smooth curve `f`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SatakeTheory

/-- A square root of the canonical bundle `ω` of the smooth curve `f : X ⟶ Spec R`: a line bundle
`L` on `X` together with an isomorphism `L ⊗ L ≅ ω`.

See more: beilinson-drinfeld-hitchin p.73
Convention: the curve is smooth over any ring, where the source takes it over ℂ. -/
structure CanonicalSquareRoot {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)
    [SmoothOfRelativeDimension 1 f] where
  /-- The line bundle `L`. -/
  lineBundle : X.LineBundle
  /-- The isomorphism from `L ⊗ L` to the canonical bundle. -/
  iso : Scheme.Modules.tensorObj lineBundle.obj lineBundle.obj ≅ Scheme.canonicalBundle f

end SatakeTheory
