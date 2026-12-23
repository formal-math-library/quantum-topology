import Canon.Manifold.GenericMorsePath

/-!
# Paths of Morse functions

Two Morse functions on a manifold lie in one component of the space of Morse functions when a smooth
family of Morse functions leads from one to the other.

## Main definitions

* `Published2.Morse.IsMorsePath I f₀ f₁ f`: the family `f t`, `0 ≤ t ≤ 1`, is a path of Morse
  functions from `f₀` to `f₁`.
-/

open scoped Manifold ContDiff

namespace Published2.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The family `f t`, `0 ≤ t ≤ 1`, of real functions on the manifold `M` is a **path of Morse
functions** from `f₀` to `f₁`: the function `(x, t) ↦ f t x` is smooth on `M × [0, 1]`, the ends are
`f 0 = f₀` and `f 1 = f₁`, and all critical points of every `f t` are non-degenerate.

See more: schommer-pries-thesis-2d-extended-tqft p.27 -/
structure IsMorsePath [FiniteDimensional ℝ E] [IsManifold I ∞ M] (f₀ f₁ : M → ℝ) (f : ℝ → M → ℝ) :
    Prop where
  /-- The family is a smooth path of functions with the given ends. -/
  isFunctionPath : Manifold.IsFunctionPath I f₀ f₁ f
  /-- Every member of the family is a Morse function. -/
  nondegenerate : ∀ t ∈ Set.Icc (0 : ℝ) 1, Manifold.AllCriticalPointsNondegenerate I (f t)

end Published2.Morse
