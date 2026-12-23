/-
The integral of a two-form over a torus parametrised by the plane.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals over parametrised tori

## Main definitions

* `Published3.torusIntegral I F η`: the integral of the two-form `η` over the torus parametrised by
  the doubly periodic map `F` of the plane.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **integral of the two-form `η` over the torus** parametrised by the map `F` of the plane,
which has the period one in both variables: the integral over the unit square of the pull-back of
`η`, that is of `η (∂F/∂s, ∂F/∂t)`.

Original citation: Spivak, Calculus on Manifolds.
See more: standard notion (Bachman, A geometric approach to differential forms, arXiv:math/0306194, Chapter 3,
Sections 6.1-6.2)
Convention: any map `F`, so that for one without periods it is the integral over the singular square; with Mathlib's defaults where `F` is not differentiable or the function not integrable. -/
noncomputable def torusIntegral (F : ℝ × ℝ → M)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) : ℝ :=
  ∫ p in Set.Icc (0 : ℝ × ℝ) 1, Manifold.pullback 𝓘(ℝ, ℝ × ℝ) I F η p ![(1, 0), (0, 1)]

end Published3
