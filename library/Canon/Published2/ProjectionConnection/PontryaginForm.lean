/-
The first Pontryagin form of the projection connection.
-/
import Canon.Published2.ChernCharacter.IdempotentForm
import Canon.Published2.ProjectionConnection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# The first Pontryagin form of the projection connection

The curvature of the projection connection of a direct summand of a trivial bundle is `P dP dP`,
with `P` the family of projections onto the summand.  This gives the first Pontryagin form
`-tr (P (dP)⁴) / 8π²`.

## Main definitions

* `Published2.ProjectionConnection.pontryaginForm`: the first Pontryagin form.
-/

open Bundle
open scoped Manifold

noncomputable section

namespace Published2.ProjectionConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The **first Pontryagin form** of a direct summand of a trivial bundle of finite rank: the form
`-tr (P (dP)⁴) / 8π²`, for the projections `P` of the trivial bundle onto the summand.  It is the
form `-tr (R²) / 8π²` of the curvature `R` of the projection connection.

Original citation: Milnor, Stasheff, Characteristic Classes.
See more: standard notion (Wernli, Lecture Notes on Spin Geometry, arXiv:1911.09766, (2.72); Nicolaescu, Notes
on Seiberg-Witten Theory)
Convention: the exterior product of one-forms is the alternating sum over all permutations without a factorial; a standard treatment has `((tr R)² - tr (R²)) / 8π²`, which is the same form if the projections are orthogonal, because then `tr R = 0`, and differs from it by an exact form in general. -/
def pontryaginForm (S : Summand I F V W) (x : M) : TangentSpace I x [⋀^Fin 4]→L[ℝ] ℝ :=
  let P (y : M) : W →L[ℝ] W := (S.incl y).comp (S.proj y)
  let tr : (W →L[ℝ] W) →L[ℝ] ℝ :=
    (LinearMap.trace ℝ W ∘ₗ ContinuousLinearMap.coeLM ℝ).toContinuousLinearMap
  (-1 / (8 * Real.pi ^ 2)) •
    (ChernCharacter.idempotentForm tr 2 (P x)).compContinuousLinearMap (mvfderiv I P x)

end Published2.ProjectionConnection
