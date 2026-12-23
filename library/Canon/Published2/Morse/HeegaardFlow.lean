/-
Morse functions and gradient-like fields that give Heegaard splittings, and the genus.
-/
import Canon.Published2.Morse.GradientLike
import Mathlib.Data.Set.Card

/-!
# Heegaard splittings from Morse functions

A self-indexing Morse function `f` on a closed three-manifold gives the Heegaard splitting into the
handlebodies `f ≤ 3/2` and `f ≥ 3/2`. The trajectories of a gradient-like field of `f` then give the
attaching circles.

## Main definitions

* `Published2.Morse.splittingGenus f`: the genus of the splitting given by the function `f`;
* `Published2.Morse.IsHeegaardFlow f ξ`: `f` is self-indexing with one minimum and one maximum, and
  `ξ` is a gradient-like field of `f`.
-/

open Manifold
open scoped Manifold ContDiff

namespace Published2.Morse

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The **genus of the Heegaard splitting** of a closed connected three-manifold that is given by
the Morse function `f`: the number of critical points of index one, minus the number of those of
index zero, plus one.

See more: sarkar-wang-algorithm-heegaard-floer p.2 ; jtz-naturality-mapping-class p.44
Convention: an integer, so that the difference is not cut off at zero; it is meant for functions that give a splitting into two handlebodies, as self-indexing ones do, and infinite sets of critical points count as empty. -/
noncomputable def splittingGenus (f : M → ℝ) : ℤ :=
  {p | IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 1}.ncard -
    {p | IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 0}.ncard + 1

/-- The function `f` and the vector field `ξ` on the closed three-manifold `M` form a **Heegaard
flow**: `f` is a self-indexing Morse function with one critical point of index zero and one of index
three, and `ξ` is a gradient-like field of `f`. The trajectories of `ξ` from one critical point to
another lead to a greater index; so those into a point of index one come from the minimum, and those
out of a point of index two go to the maximum.

See more: sarkar-wang-algorithm-heegaard-floer p.2 ; ozsvath-szabo-holomorphic-disks p.5
Convention: one minimum and one maximum, the usual choice `k = 1` of the source; no orientation and no base point are recorded; `M` is connected because the minimum is unique. -/
structure IsHeegaardFlow [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] (f : M → ℝ)
    (ξ : ∀ x : M, TangentSpace (𝓡 3) x) : Prop where
  /-- The function is self-indexing. -/
  isSelfIndexing : IsSelfIndexing (𝓡 3) f
  /-- The field is gradient-like for the function. -/
  isGradientLike : IsGradientLike (𝓡 3) f ξ
  /-- There is one critical point of index zero, and one of index three. -/
  existsUnique : ∀ k ∈ ({0, 3} : Set ℕ),
    ∃! p, IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = k

end Published2.Morse
