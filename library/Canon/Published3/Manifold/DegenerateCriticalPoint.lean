import Canon.Manifold.Morse

/-!
# Degenerate critical points

A generic function has none of them, and a generic one-parameter family of functions has them at
isolated times only.

## Main definitions

* `Published3.IsDegenerateCriticalPoint I f x`: the critical point `x` of `f` is degenerate.
-/

open Manifold
open scoped Manifold

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The point `x` is a **degenerate critical point** of the function `f` on the manifold `M`: it is
a critical point in the interior of `M` and it is not non-degenerate, so that the Hessian of `f`
at `x` has a non-zero vector in its kernel.

See more: jtz-naturality-mapping-class p.26
Convention: only interior points are degenerate or non-degenerate critical points; `f` is smooth in the source, and here any function, whose Hessian is zero where it has no second derivative. -/
def IsDegenerateCriticalPoint [FiniteDimensional ℝ E] [IsManifold I 2 M] (f : M → ℝ) (x : M) :
    Prop :=
  I.IsInteriorPoint x ∧ IsCriticalPoint I f x ∧ ¬ IsNondegenerateCriticalPointB I f x

end Published3
