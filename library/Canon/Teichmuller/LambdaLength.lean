/-
Penner's lambda lengths of arcs on decorated Teichmüller space.
-/
import Canon.Teichmuller.Decorated
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Lambda lengths

The signed length `δ` of an arc between the horocycles at its ends gives two functions on
decorated Teichmüller space that differ by the factor `√2`: the lambda length `√2 exp (δ / 2)`,
for which the h-lengths and Kashaev's formulas have no constants, and the Penner coordinate
`exp (δ / 2)` of the cluster algebra literature.

## Main definitions

* `Teichmuller.DecoratedSpace.lambdaLength x A`: `√2 exp (δ / 2)`.
* `Teichmuller.DecoratedSpace.pennerCoordinate x A`: `exp (δ / 2)`.
-/

noncomputable section

namespace Teichmuller.DecoratedSpace

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

/-- **The lambda length** of the arc `A` at the point `x` of decorated Teichmüller space:
`√2 exp (δ / 2)`, where `δ` is the signed length of the geodesic of `A` between the horocycles at
its two ends, negative when they overlap.

See more: kashaev-quantization-teichmuller p.4
Convention: normalised with the factor `√2`, as in Kashaev's formula (3); a set that is no arc between two cusps gets the default `√2` of `signedLength`'s default `0`. -/
def lambdaLength (x : DecoratedSpace ι) (A : Set S) : ℝ :=
  Real.sqrt 2 * Real.exp (signedLength x A / 2)

/-- **The Penner coordinate** of the arc `A` at the point `x` of decorated Teichmüller space: the
exponential of half the signed length of the geodesic of `A` between the horocycles at its two
ends.

See more: gsv-cluster-algebras-weil p.8
Convention: without the factor `√2` of `lambdaLength`; a set that is no arc between two cusps gets the default `1` of `signedLength`'s default `0`. -/
def pennerCoordinate (x : DecoratedSpace ι) (A : Set S) : ℝ :=
  Real.exp (signedLength x A / 2)

end Teichmuller.DecoratedSpace
