import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# The multilinear extension of a function on the Boolean cube

## Main definitions

* `Published2.BooleanCube.multilinearExtension f`: the multilinear extension of `f`.
-/

namespace Published2.BooleanCube

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The **multilinear extension** of a function `f` on the vertices of the cube `{0, 1}^ι`: the
function `x ↦ ∑_b f(b) ∏_{b_i = 1} x_i ∏_{b_i = 0} (1 - x_i)` of the variables `x_i`, which is of
degree at most one in each of them and agrees with `f` on the vertices.  For real numbers `x_i`
between `0` and `1` it is the mean of `f` at a vertex with independent coordinates, the coordinate
`i` being `1` with probability `x_i`.

See more: standard textbooks
Convention: the coordinates `1` and `0` of a vertex are `true` and `false`; the values may lie in any commutative ring, the usual one being `ℝ`. -/
def multilinearExtension (f : (ι → Bool) → R) (x : ι → R) : R :=
  ∑ b, f b * ∏ i, if b i then x i else 1 - x i

end Published2.BooleanCube
