/-
The scalars of the quasi-idempotents of the Hecke algebra.
-/
import Canon.Combinatorics.Young.Diagram
import Canon.QuantumGroup.QNumber

/-!
# The scalar of the quasi-idempotent of a Young diagram

For a Young diagram with `n` cells Aiston and Morton define an element of the Hecke algebra of the
braids on `n` strands, from symmetrisers along the rows and antisymmetrisers along the columns.  Its
square is a multiple of it, by a product of quantum hook lengths and a power of the parameter.

## Main definitions

* `Published2.YoungDiagram.hookScalar s μ`: this scalar.
-/

namespace Published2.YoungDiagram

/-- The scalar by which the quasi-idempotent of the Young diagram `μ` is multiplied when it is
squared: the product, over the cells of `μ`, of the quantum hook length `[h]` at `s` and the power
`s ^ (j - i)`, where the cell is in row `i` and column `j`.

See more: aiston-morton-idempotents-hecke p.14
Convention: `s` is any unit of a commutative ring. -/
def hookScalar {R : Type*} [CommRing R] (s : Rˣ) (μ : YoungDiagram) : R :=
  ∏ c ∈ μ.cells, ((s ^ ((c.2 : ℤ) - c.1) : Rˣ) : R) * QuantumGroup.qInt s (μ.hookLength c)

end Published2.YoungDiagram
