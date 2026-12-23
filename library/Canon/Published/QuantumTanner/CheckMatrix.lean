/-
The parity-check matrices of quantum Tanner codes.
-/
import Canon.Published.QuantumTanner.LocalView
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The check matrices of quantum Tanner codes

A quantum Tanner code is a code on the squares of a left-right Cayley complex. Its checks of one
type are the words of a tensor product of two small codes, placed on the squares around each vertex
of even parity; those of the other type belong to the vertices of odd parity.

* `Published.QuantumTanner.vertexChecks`: the checks at the vertices of one copy of the group.
* `Published.QuantumTanner.checkMatrix`: the checks at all vertices of one parity.
-/

namespace Published.QuantumTanner

open scoped Kronecker

variable {G A B I J F : Type*} [Group G] [DecidableEq G] [CommSemiring F]

/-- The *local checks at the vertices of one copy of the group*. The rows of `H` and `K` span two
codes of words on `A` and on `B`, so the products of a row of `H` and a row of `K` span the tensor
product of these codes. For each vertex `g` in the copy `s` and each pair of rows, the matrix has
the row that has this product on the squares around the vertex, at their labels, and zero on all
other squares.

See more: abn-nlts-hamiltonians-good p.9
See more: standard notion (A. Leverrier and G. Zémor, Quantum Tanner codes)
Convention: the local codes are given by matrices whose rows span them, over any commutative semiring; the complex is the quadripartite one of `Published.QuantumTanner.corner`. -/
def vertexChecks (α : A → G) (β : B → G) (H : Matrix I A F) (K : Matrix J B F) (s : Bool × Bool) :
    Matrix (G × I × J) (G × A × B) F :=
  .of fun r q => if corner α β q s = r.1 then (H ⊗ₖ K) r.2 q.2 else 0

/-- The *check matrix of one type of a quantum Tanner code*: the local checks, given by `H` and `K`,
at all vertices of one parity. The vertices of even parity (`odd = false`) are those in the copies
`(+, +)` and `(-, -)` of the group, the vertices of odd parity (`odd = true`) those in the copies
`(+, -)` and `(-, +)`. A quantum Tanner code has one such matrix for each parity, where the local
codes for the odd vertices are orthogonal to those for the even ones.

See more: abn-nlts-hamiltonians-good p.9
See more: abn-nlts-hamiltonians-good p.7
See more: standard notion (A. Leverrier and G. Zémor, Quantum Tanner codes)
Convention: a Tanner code is given by its check matrix: the words in the kernel are those whose local views at the vertices of this parity are orthogonal to the tensor product of the codes that `H` and `K` span; the index of a row begins with the first sign of the copy. -/
def checkMatrix (α : A → G) (β : B → G) (H : Matrix I A F) (K : Matrix J B F) (odd : Bool) :
    Matrix (Bool × G × I × J) (G × A × B) F :=
  .of fun r => vertexChecks α β H K (r.1, r.1 ^^ odd) r.2

end Published.QuantumTanner
