/-
Levels of a Morse function below which the manifold is a handlebody.
-/
import Canon.Published2.Morse.GradientLike
import Mathlib.Data.Set.Card

/-!
# Handlebody levels

Let `f` be a Morse function on a closed manifold. If the critical points below a regular level are
one of index zero and `g` of index one, then the part of the manifold below this level is a ball
with `g` handles of index one, a handlebody of genus `g`.

## Main definition

* `Published2.Morse.IsHandlebodyLevel f ξ c g`: the number `c` is such a level of the function `f`
  with the gradient-like field `ξ`.
-/

open Manifold
open scoped Manifold ContDiff

namespace Published2.Morse

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The number `c` is a **handlebody level of genus `g`** of the function `f` on the closed manifold
`M` with its gradient-like field `ξ`: it is a regular value, and the critical points with smaller
values are one of index zero, the source of the trajectories, and `g` of index one. Then the set
`f ≤ c` is a handlebody of genus `g`, as the set `f ≤ 3/2` is on a three-manifold for a
self-indexing function with one minimum and `g` critical points of index one.

See more: sarkar-wang-algorithm-heegaard-floer p.2
Convention: one point of index zero, the usual choice `k = 1` of the source; any dimension, any level and any order of the critical values, where the source has the level `3/2` of a self-indexing function on a three-manifold. -/
structure IsHandlebodyLevel [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] (f : M → ℝ)
    (ξ : ∀ x : M, TangentSpace (𝓡 n) x) (c : ℝ) (g : ℕ) : Prop where
  /-- The field is gradient-like for the function. -/
  isGradientLike : IsGradientLike (𝓡 n) f ξ
  /-- The level is regular. -/
  apply_ne : ∀ p, IsCriticalPoint (𝓡 n) f p → f p ≠ c
  /-- Below the level there is one critical point of index zero. -/
  existsUnique_minimum :
    ∃! p, IsCriticalPoint (𝓡 n) f p ∧ f p < c ∧ morseIndexB (𝓡 n) f p = 0
  /-- Below the level there are `g` critical points of index one. -/
  encard_saddles :
    {p | IsCriticalPoint (𝓡 n) f p ∧ f p < c ∧ morseIndexB (𝓡 n) f p = 1}.encard = g
  /-- Below the level there are no other critical points. -/
  index_le_one : ∀ p, IsCriticalPoint (𝓡 n) f p → f p < c → morseIndexB (𝓡 n) f p ≤ 1

end Published2.Morse
