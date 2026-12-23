/-
Morse functions that close up a 4-dimensional handlebody by 3-handles and a 4-handle.
-/
import Canon.Export.Manifold.PseudoGradient

/-!
# Closing functions

A closed 4-manifold is cut along a level of a Morse function into the union of its handles of index
at most two and the union of its 3-handles and its 4-handle. A closing function is such a function
for a given handlebody: the interior of the handlebody is the part below the level.

## Main definitions

* `Published2.DottedLink.IsClosingFunction U k₁ k₂ f b`: below the level `b` the Morse function `f`
  has the handlebody `U` with `k₁` handles of index one and `k₂` handles of index two, above it
  3-handles and a 4-handle.
-/

open Manifold
open scoped Manifold ContDiff

namespace Published2.DottedLink

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W]

/-- The function `f` on the 4-manifold `W`, with the level `b`, **closes up the handlebody** whose
interior is the open subset `U` of `W` and which has one 0-handle, `k₁` handles of index one and
`k₂` handles of index two. It is a Morse function whose critical points come in the order of their
indices. The part of `W` below the level `b` is `U`, and there the function has one critical point
for every handle, of the same index. Above the level there are critical points of index three and a
single one of index four.

Original citation: Milnor, Lectures on the h-Cobordism Theorem.
See more: barenz-barrett-dichromatic-state-sum p.19 ; barenz-barrett-dichromatic-state-sum p.20 ;
Friedl, Algebraic topology I - VI, Proposition 105.10; Benedetti, Lectures on Differential Topology,
arXiv:1907.10297
Convention: meant for a closed manifold `W`; the interior of the handlebody of a link with dots is described by `Published2.DottedLink.IsHandlebodyEmbedding`; critical points of one index may have different values; the level `b` is regular. -/
structure IsClosingFunction (U : Set W) (k₁ k₂ : ℕ) (f : W → ℝ) (b : ℝ) : Prop where
  /-- The function is a Morse function. -/
  isMorseFunction : Export.Manifold.IsMorseFunction 4 f
  /-- The part below the level is the interior of the handlebody. -/
  sublevel_eq : {x | f x < b} = U
  /-- The critical points come in the order of their indices. -/
  lt_of_index_lt : ∀ x y, IsCriticalPoint (𝓡 4) f x → IsCriticalPoint (𝓡 4) f y →
    morseIndexB (𝓡 4) f x < morseIndexB (𝓡 4) f y → f x < f y
  /-- The level separates the indices up to two from the higher ones. -/
  index_le_two_or : ∀ x, IsCriticalPoint (𝓡 4) f x →
    f x < b ∧ morseIndexB (𝓡 4) f x ≤ 2 ∨ b < f x ∧ 3 ≤ morseIndexB (𝓡 4) f x
  /-- There is one critical point of index zero. -/
  existsUnique_index_zero : ∃! x, IsCriticalPoint (𝓡 4) f x ∧ morseIndexB (𝓡 4) f x = 0
  /-- There is one critical point of index one for every handle of index one. -/
  encard_index_one : {x | IsCriticalPoint (𝓡 4) f x ∧ morseIndexB (𝓡 4) f x = 1}.encard = k₁
  /-- There is one critical point of index two for every handle of index two. -/
  encard_index_two : {x | IsCriticalPoint (𝓡 4) f x ∧ morseIndexB (𝓡 4) f x = 2}.encard = k₂
  /-- There is one critical point of index four. -/
  existsUnique_index_four : ∃! x, IsCriticalPoint (𝓡 4) f x ∧ morseIndexB (𝓡 4) f x = 4

end Published2.DottedLink
