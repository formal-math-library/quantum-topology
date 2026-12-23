/-
Cobordisms between two levels of a function all of whose critical points have the same index.
-/
import Canon.Manifold.Morse
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Slabs made of handles of one index

Let `a < b` be regular values of a function `f` on a manifold such that all critical points of `f`
between the levels `a` and `b` are non-degenerate and of index `k`. Then the part `f⁻¹[a, b]` is a
cobordism from the level `a` to the level `b` that arises from a collar of the level `a` by
attaching a handle of index `k` for every critical point, and the level `b` arises from the level
`a` by surgery along the attaching spheres. The middle part of a handle decomposition of a
4-manifold is the case `k = 2`.

## Main definition

* `Published2.Morse.IsHandleSlab I f k a b`: the part between the levels `a` and `b` is of this
  kind.
-/

open Manifold Set
open scoped Manifold ContDiff

namespace Published2.Morse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The part `f⁻¹[a, b]` of the manifold `M` is a **slab of handles of index `k`**: a compact
cobordism between the levels `a < b` of the function `f`, on which `f` is a Morse function, regular
on both levels, and all of whose handles, the critical points of `f`, have the same index `k`. In
dimension three such cobordisms are the compression bodies.

See more: mark-torsion-tqft-sw p.14
Convention: the dimension is arbitrary; any number of critical points, none included, and several of them may have the same value; the slab may be a part of a larger manifold, or its levels may lie on the boundary of `M`. -/
structure IsHandleSlab (f : M → ℝ) (k : ℕ) (a b : ℝ) : Prop where
  /-- The levels are in order. -/
  lt : a < b
  /-- The slab is compact. -/
  isCompact : IsCompact (f ⁻¹' Icc a b)
  /-- The function is smooth at the points of the slab. -/
  contMDiffAt : ∀ x, f x ∈ Icc a b → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x
  /-- Between the levels there is no boundary. -/
  isInteriorPoint : ∀ x, f x ∈ Ioo a b → I.IsInteriorPoint x
  /-- Both levels are regular. -/
  not_isCriticalPoint : ∀ x, f x = a ∨ f x = b → ¬IsCriticalPoint I f x
  /-- The critical points in the slab are non-degenerate. -/
  nondegenerate : ∀ x, f x ∈ Ioo a b → IsCriticalPoint I f x → IsNondegenerateCriticalPointB I f x
  /-- The critical points in the slab have index `k`. -/
  morseIndexB_eq : ∀ x, f x ∈ Ioo a b → IsCriticalPoint I f x → morseIndexB I f x = k

end Published2.Morse
