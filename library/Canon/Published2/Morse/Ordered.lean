/-
Morse functions whose critical values are ordered by the index.
-/
import Canon.Manifold.Morse
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Ordered Morse functions

A Morse function gives a handle decomposition in which the handles are attached in the order of their
indices when its critical points of smaller index have smaller values.  The two sides of a level
between them are then the union of the handles of small index and the union of the others.

## Main definitions

* `Published2.Morse.IsOrdered I f`: `f` is a Morse function of this kind.
* `Published2.Morse.IsSeparatingLevel I f k a`: the level `a` of the Morse function `f` separates the
  critical points of index at most `k` from the others.
-/

open Manifold
open scoped Manifold ContDiff

namespace Published2.Morse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- The function `f` on the manifold `M` is an **ordered Morse function**: it is smooth, all its
critical points are non-degenerate, and a critical point of smaller index has a smaller value.

See more: standard notion (Laudenbach, A proof of Reidemeister-Singer's theorem by Cerf's methods,
arXiv:1202.1130, Section 1)
Convention: critical points of the same index may have different values, and nothing is asked of the values on the boundary. -/
structure IsOrdered [FiniteDimensional ℝ E] [IsManifold I ∞ M] (f : M → ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ f
  /-- Every critical point is non-degenerate. -/
  nondegenerate : ∀ p, IsCriticalPoint I f p → IsNondegenerateCriticalPointB I f p
  /-- Critical points of smaller index have smaller values. -/
  lt : ∀ p q, IsCriticalPoint I f p → IsCriticalPoint I f q →
    morseIndexB I f p < morseIndexB I f q → f p < f q

/-- The level `a` of the Morse function `f` **separates the critical points at the index `k`**: those
of index at most `k` lie below the level and those of greater index lie above it.

See more: standard notion (Laudenbach, A proof of Reidemeister-Singer's theorem by Cerf's methods,
arXiv:1202.1130, Section 1)
Convention: on a manifold with boundary nothing is asked of the values on the boundary. -/
structure IsSeparatingLevel [FiniteDimensional ℝ E] [IsManifold I ∞ M] (f : M → ℝ) (k : ℕ) (a : ℝ) :
    Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ f
  /-- Every critical point is non-degenerate. -/
  nondegenerate : ∀ p, IsCriticalPoint I f p → IsNondegenerateCriticalPointB I f p
  /-- The critical points of index at most `k` lie below the level. -/
  lt_of_le : ∀ p, IsCriticalPoint I f p → morseIndexB I f p ≤ k → f p < a
  /-- The critical points of greater index lie above the level. -/
  lt_of_lt : ∀ p, IsCriticalPoint I f p → k < morseIndexB I f p → a < f p

end Published2.Morse
