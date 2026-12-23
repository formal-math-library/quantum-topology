import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Star.Basic
import Mathlib.Combinatorics.Quiver.Path.Weight

/-!
# The central projections of a string algebra

The edges of a graph act by partial isometries on a Hilbert space, and a walk acts by the product of
its edges.  The strings of length `n` from a vertex `a` are the pairs `(ξ, η)` of walks of `n` steps
from `a` with the same last vertex.  They act by `s_ξ s_η^*` and span the string algebra, a sum of
matrix algebras, one for each of the last vertices.

## Main definition

* `Published3.stringProjection s a v n`: the unit of the matrix algebra for the last vertex `v`.
-/

namespace Published3

variable {V A : Type*} [Quiver V]

/-- The **minimal central projection** for the vertex `v` of the algebra of strings of length `n`
from the vertex `a`: the sum of the elements `s_ξ s_ξ^*` over the walks `ξ` of `n` steps from `a` to
`v`.  The edges `e` of the graph are given as elements `s e` of a star ring, and `s_ξ` is their
product along `ξ`, with the first edge on the left.

See more: standard textbooks
Convention: the walk without edges acts as `1`, so for `n = 0` the value at `v = a` is `1` and not the projection of the vertex `a`; the elements `s e` are partial isometries with orthogonal ranges, and the number of walks is finite, in all uses, but the definition does not ask for it. -/
noncomputable def stringProjection [Semiring A] [StarRing A] (s : ∀ {v w : V}, (v ⟶ w) → A)
    (a v : V) (n : ℕ) : A :=
  ∑ᶠ ξ : {ξ : Quiver.Path a v // ξ.length = n}, ξ.1.weight s * star (ξ.1.weight s)

end Published3
