import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Morse functions

We define critical points and non-degenerate critical points of a real function on a manifold over
any real model with corners, Morse functions, and Morse functions adapted to two parts of a
manifold, the form in which a cobordism is cut into elementary cobordisms.

## Main definitions

* `IsCriticalPoint I f x`: `f` is differentiable at `x` and its differential vanishes there.
* `chartHessian I f x`: the second derivative of `f` at `x`, read in the preferred chart at `x`.
* `IsNondegenerateCriticalPoint I f x`: an interior critical point with non-degenerate Hessian.
* `IsMorseFunction I f`: a smooth function all of whose critical points are non-degenerate.
* `IsAdaptedMorseFunction I f A B`: on a manifold with boundary `A ∪ B`, a Morse function with
  values in `[0, 1]` that is `0` exactly on `A` and `1` exactly on `B`, with finitely many critical
  points, of distinct values different from `0` and `1`.
-/

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- `x` is a critical point of the real function `f`: the differential of `f` exists at `x` and is
zero.


-/
def IsCriticalPoint (f : M → ℝ) (x : M) : Prop :=
  MDifferentiableAt I 𝓘(ℝ, ℝ) f x ∧ mfderiv I 𝓘(ℝ, ℝ) f x = 0

/-- The second derivative at the image of `x` of `f` read in the preferred chart at `x`, as a
bilinear form on the model vector space. It is meaningful at interior points where `f` is twice
continuously differentiable. -/
noncomputable def chartHessian (f : M → ℝ) (x : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x).symm)) (extChartAt I x x)

/-- `x` is a non-degenerate critical point of `f`: an interior point near which `f` is twice
continuously differentiable, where the differential vanishes and where the Hessian, the second
derivative in a chart, is a non-degenerate bilinear form.


-/
def IsNondegenerateCriticalPoint (f : M → ℝ) (x : M) : Prop :=
  I.IsInteriorPoint x ∧ ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x ∧ IsCriticalPoint I f x ∧
    ∀ u : E, (∀ v : E, chartHessian I f x u v = 0) → u = 0

/-- A Morse function: a smooth real function whose critical points are all non-degenerate, and so
lie in the interior.


-/
def IsMorseFunction (f : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ ∀ x, IsCriticalPoint I f x → IsNondegenerateCriticalPoint I f x

/-- A Morse function adapted to the ends `A` and `B` of a cobordism: the boundary of the manifold
is `A ∪ B`, the values lie in `[0, 1]`, the value `0` is taken exactly on `A` and `1` exactly on
`B`, the differential vanishes at only finitely many points, and distinct critical points have
distinct values, none of them `0` or `1`.

-/
structure IsAdaptedMorseFunction (f : M → ℝ) (A B : Set M) : Prop where
  /-- The function is smooth and its critical points are interior and non-degenerate. -/
  isMorse : IsMorseFunction I f
  /-- All values lie in the unit interval. -/
  mem_Icc (x : M) : f x ∈ Icc (0 : ℝ) 1
  /-- The zero set is `A`. -/
  preimage_zero : f ⁻¹' {0} = A
  /-- The set where the value is one is `B`. -/
  preimage_one : f ⁻¹' {1} = B
  /-- The two ends make up the boundary. -/
  boundary_eq : I.boundary M = A ∪ B
  /-- There are only finitely many critical points. -/
  finite_criticalPoints : {x | IsCriticalPoint I f x}.Finite
  /-- Distinct critical points have distinct values. -/
  injOn_criticalPoints : InjOn f {x | IsCriticalPoint I f x}
  /-- No critical value is an end of the interval. -/
  criticalValue_mem_Ioo {x : M} (hx : IsCriticalPoint I f x) : f x ∈ Ioo (0 : ℝ) 1

end Canon
