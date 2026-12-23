import Canon.Manifold.Morse

/-!
# Nondegenerate minima

A nondegenerate critical point of a function on a manifold is a local minimum exactly if its index
is zero.

* `Published2.Morse.IsNondegenerateMinimum`: nondegenerate minima of a function.
-/

namespace Published2.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- The point `x` is a nondegenerate minimum of the function `f` on the manifold `M`: a
nondegenerate critical point of index `0`. The second derivative of `f` at `x` is positive in every
direction.

See more: nadler-zaslow-constructible-fukaya p.19
Convention: only interior points of `M` qualify, as for all nondegenerate critical points. -/
def IsNondegenerateMinimum (f : M → ℝ) (x : M) : Prop :=
  Manifold.IsNondegenerateCriticalPointB I f x ∧ Manifold.morseIndexB I f x = 0

end Published2.Morse
