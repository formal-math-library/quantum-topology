import Canon.Grid.Grading
import Canon.Grid.State
import Mathlib.Data.Real.Basic

/-!
# The `t`-modified grading of a grid complex

The `t`-modified complex of a knot, for a real number `t` with `0 ≤ t ≤ 2`, has the same generators
as its knot Floer complex, over a ring of power series in one variable `v` with real exponents.  Its
grading combines the Maslov and the Alexander grading.  For a grid diagram the generators are the
grid states.

## Main definitions

* `Published3.Grid.tModifiedGrading G t x α`: the `t`-modified grading of `v^α · x`.
-/

namespace Published3.Grid

variable {n : ℕ}

/-- The **`t`-modified grading** of the element `v^α · x` of the `t`-modified complex of a grid
diagram `G`, where `x` is a grid state: the number `gr_t(x) - α` with `gr_t(x) = M(x) - t A(x)`, for
the Maslov grading `M` and the Alexander grading `A`.  So `v` lowers the grading by one.

See more: oss-concordance-homomorphisms-knot p.20
See more: oss-concordance-homomorphisms-knot p.22
Convention: `t` and `α` are any real numbers; the Alexander grading of a link is the sum of those of its components. -/
noncomputable def tModifiedGrading (G : Grid.Diagram n) (t : ℝ) (x : Grid.State n) (α : ℝ) : ℝ :=
  G.maslov x - t * ((∑ c, G.alexander x c : ℚ) : ℝ) - α

end Published3.Grid
