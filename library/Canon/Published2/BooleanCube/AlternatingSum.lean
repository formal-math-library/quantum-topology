/-
The alternating sum of a function over the vertices of a cube.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

/-!
# The alternating sum over the vertices of a cube

Finite type invariants are defined by alternating sums: several changes of a link or of a manifold
can be made independently of each other, so that the results are indexed by the vertices of a cube,
and one takes the sum of their classes with alternating signs.

## Main definitions

* `Published2.BooleanCube.alternatingSum f`: the alternating sum of the function `f`.
-/

open Finset

namespace Published2.BooleanCube

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A]

/-- The **alternating sum** `∑_b (-1)^{m(b)} f(b)` of a function `f` over the vertices `b` of the
cube `{0, 1}^ι`, where `m(b)` is the number of coordinates of `b` that are `0`.

The bracket `[γ; S₁, …, S_l]` of a link `γ` and disjoint claspers `S₁, …, S_l` is the sum for the
function `f` that sends `b` to the class of the result of surgery on those `S_i` with `b_i = 1`.

See more: habiro-claspers p.48
Convention: the function is arbitrary, with values in any abelian group; the coordinates `1` and `0` of a vertex are `true` and `false`, and a vertex stands for the set of its coordinates `1`, so the sign is that of the source. -/
def alternatingSum (f : (ι → Bool) → A) : A :=
  ∑ b, (-1 : ℤ) ^ #{i | b i = false} • f b

end Published2.BooleanCube
