/-
The Jones projections of the inclusions over several steps of a tower.
-/
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.List.Defs

/-!
# Multi-step Jones projections

In the tower `M 0 ⊆ M 1 ⊆ M 2 ⊆ ⋯` of a subfactor the algebra `M (i + 2 k)` is the basic
construction of the inclusion `M i ⊆ M (i + k)`. The Jones projection of this inclusion is a word in
the Jones projections of the single steps.

## Main definition

* `Published2.multiStepJonesProjection d e i k`: this word.
-/

namespace Published2

/-- The **`k`-step Jones projection** of the inclusion of the level `i` in the level `i + k` of a
tower with Jones projections `e 1`, `e 2`, … and index `d ^ 2`: the product of `d ^ (k (k - 1))` and
of the `k` words `e (i + k + r) e (i + k + r - 1) ⋯ e (i + r + 1)` of length `k`, in the order
`r = 0, …, k - 1`.

See more: jones-penneys-embedding-theorem-finite p.6
See more: chen-standard-lambda-lattices p.11 -/
def multiStepJonesProjection {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (d : R)
    (e : ℕ → A) (i k : ℕ) : A :=
  d ^ (k * (k - 1)) •
    ((List.range k).map fun r => ((List.range k).map fun s => e (i + k + r - s)).prod).prod

end Published2
