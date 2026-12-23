import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# The number `n(λ)` of a partition

The number `n(λ)` is an exponent in the theory of Macdonald functions: the modified Macdonald
function of `λ` contains the factor `t^(n(λ))`.

## Main definitions

* `Published3.coLegSum μ`: the number `n(μ)` of a Young diagram `μ`.
-/

namespace Published3

/-- The number `n(μ)` of a partition: the sum over the boxes of its Young diagram of the number of
rows that precede the box. It is also the sum of the legs of the boxes, and `∑ (i - 1) μ_i`.

See more: gorsky-negut-refined-knot-invariants p.13
Convention: `b.1` is the number of the row of the box `b`, counted from 0, the source's `l'`; the parts of the partition are the lengths of the rows. -/
def coLegSum (μ : YoungDiagram) : ℕ :=
  ∑ b ∈ μ.cells, b.1

end Published3
