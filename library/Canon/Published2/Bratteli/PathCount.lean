/-
Ascending paths in a Bratteli diagram.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Notation.Indicator

/-!
# Path counts in a Bratteli diagram

A Bratteli diagram records how the simple modules of the algebras `A₀ ⊆ A₁ ⊆ ⋯` restrict to the
algebra before.  Its vertices are arranged in levels `V 0, V 1, …`, and `mult x y` edges lead from a
vertex `x` of one level to a vertex `y` of the next.  If `A₀` consists of the scalars, then level
`0` is a single vertex, the root, and the dimension of a simple module is the number of paths that
ascend from the root to its vertex.

## Main definition

* `Published2.Bratteli.pathCount V mult n y`: the number of ascending paths from level `0` to the
  vertex `y` of level `n`.
-/

namespace Published2.Bratteli

variable {ι : Type*}

/-- The number of ascending paths from level `0` of a Bratteli diagram to the vertex `y` of level
`n`.  The vertices of level `n` form the set `V n`, and `mult x y` is the number of edges from `x`
up to `y`.  A vertex of level `0` is reached by the path without edges.  A vertex `y` of level
`n + 1` is reached through each vertex `x` of level `n` in as many ways as there are paths to `x`,
times the number of edges from `x` to `y`.  There is no path to a point `y` that is not a vertex of
level `n`.

If the diagram is that of a tower of semisimple algebras that starts with the scalars, this is the
dimension of the simple module of the vertex `y`.

See more: crampe-d-andecy-fused-braids-centralisers p.64
Convention: the levels are finite in the source; if infinitely many vertices of level `n` contribute to a sum, the sum is set to zero. -/
noncomputable def pathCount (V : ℕ → Set ι) (mult : ι → ι → ℕ) : ℕ → ι → ℕ
  | 0 => (V 0).indicator 1
  | n + 1 => (V (n + 1)).indicator fun y => ∑ᶠ x, pathCount V mult n x * mult x y

end Published2.Bratteli
