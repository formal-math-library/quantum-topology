/-
The braiding matrix of a Cartan datum.
-/
import Canon.QuantumGroup.CartanDatum

/-!
# The braiding matrix of a Cartan datum

A braided vector space of diagonal type with basis `x_i` is given by the entries `q_ij` of its
braiding matrix: the braiding sends `x_i ⊗ x_j` to `q_ij • (x_j ⊗ x_i)`.  A symmetrizable Cartan
matrix and a unit `q` give such a matrix.  Its Nichols algebra is, for `q` transcendental, the
positive part of the quantum group.

## Main definition

* `Published3.Nichols.cartanBraiding C q`: the braiding matrix with the entries `q ^ (d i * a i j)`.
-/

namespace Published3.Nichols

/-- The **braiding matrix of a Cartan datum** `C` at a unit `q`: its entries are the powers
`q ^ (d i * a i j)`, where `a i j` are the Cartan integers and `d i` the symmetrizers.

See more: andruskiewitsch-schneider-pointed-hopf p.34
Convention: the braided vector space of the source is recorded by the entries of its braiding matrix, units of a commutative ring `k`; the index set may be infinite. -/
def cartanBraiding {k I : Type*} [CommRing k] (C : QuantumGroup.CartanDatum I) (q : kˣ) (i j : I) :
    kˣ :=
  q ^ C.pairing i j

end Published3.Nichols
