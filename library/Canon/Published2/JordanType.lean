import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Nilpotent operators and partitions

The conjugacy classes of nilpotent operators on a vector space of dimension `n` are labelled by the
partitions of `n`, the parts being the sizes of the Jordan blocks. The cells of a Young diagram
label a basis in which the operator is in normal form.

## Main definitions

* `Published2.JordanType.nilpotent b`: the nilpotent operator with a Jordan block for each row.
-/

namespace Published2.JordanType

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {μ : YoungDiagram}

/-- The *nilpotent operator with Jordan decomposition* `μ = (μ₀, μ₁, …)`, for a basis `b` labelled
by the cells of the Young diagram `μ`: it sends the basis vector of a cell to that of the next cell
of its row, and the basis vector of the last cell of a row to `0`. It has one Jordan block for each
row of `μ`, of size the length of the row.

See more: khovanov-crossingless-matchings-cohomology p.4
Convention: a basis of a module over any commutative ring, in the source of a complex vector space. -/
noncomputable def nilpotent (b : Module.Basis μ.cells R V) : Module.End R V :=
  b.constr ℕ fun c => if h : (c.1.1, c.1.2 + 1) ∈ μ.cells then b ⟨_, h⟩ else 0

end Published2.JordanType
