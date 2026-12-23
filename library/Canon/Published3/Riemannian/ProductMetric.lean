/-
The product of two Riemannian metrics.
-/
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Product of two Riemannian metrics

* `Published3.Riemannian.productMetric g h L`: the product of the metrics `g` and `h`, in linear
  coordinates on the product of their manifolds.
-/

namespace Published3.Riemannian

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **product metric** of the metrics `g` and `h`, which are given in coordinates, on the
product of their manifolds: the sum `π^*g + σ^*h` of their pull-backs by the two projections `π`
and `σ`. The product manifold has linear coordinates in the space `V`: `L` takes them to the pair of
the coordinates of the two factors. If `h` is the metric `ds²` of the line `F = ℝ`, this is the
metric `g + ds²` on the product with a line.

Original citation: O'Neill, Semi-Riemannian Geometry with Applications to Relativity.
See more: standard notion (Hatzinikitas, A note on doubly warped product spaces, arXiv:1403.0204, Definition
2.1, case h = f = 1)
Convention: a metric in coordinates is a function from the coordinate space to bilinear forms; for V = E × F take the identity as L. -/
noncomputable def productMetric (g : E → E →L[ℝ] E →L[ℝ] ℝ) (h : F → F →L[ℝ] F →L[ℝ] ℝ)
    (L : V ≃L[ℝ] E × F) (y : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  let π : V →L[ℝ] E := (ContinuousLinearMap.fst ℝ E F).comp (L : V →L[ℝ] E × F)
  let σ : V →L[ℝ] F := (ContinuousLinearMap.snd ℝ E F).comp (L : V →L[ℝ] E × F)
  (g (π y)).bilinearComp π π + (h (σ y)).bilinearComp σ σ

end Published3.Riemannian
