/-
The Gram matrix of the simple coroots of a Cartan datum.
-/
import Mathlib.Data.Rat.Cast.Defs
import Canon.QuantumGroup.CartanDatum

/-!
# The Gram matrix of the simple coroots

A Cartan datum with Cartan matrix `a` and symmetrizers `d` gives an invariant symmetric form on
the span of its simple coroots `α_i^∨`, the one for which the simple roots have the products
`(α_i, α_j) = d_i a_ij` and `α_i^∨` corresponds to `α_i / d_i`.

## Main definition

* `Published3.corootGram C`: the matrix of the products `(α_i^∨, α_j^∨) = a_ij / d_j`.
-/

namespace Published3

variable {I : Type*}

/-- The Gram matrix of the simple coroots of a Cartan datum, with Cartan matrix `a` and
symmetrizers `d`: its entries are the products `(α_i^∨, α_j^∨) = a_ij / d_j` for the standard
invariant symmetric form of the datum.  Since `d_i a_ij = d_j a_ji`, the entry is also `a_ji / d_i`.

See more: standard notion (Kleshchev, Lectures on Infinite Dimensional Lie Algebras, §2.2, (2.3) and (2.5);
Jeong, Kang and Kashiwara, Crystal bases for quantum generalized Kac-Moody algebras,
arXiv:math/0305390)
Convention: the form is normalised by the symmetrizers of the datum, so that the simple roots have the products `(α_i, α_j) = d_i a_ij`. -/
def corootGram (C : QuantumGroup.CartanDatum I) : Matrix I I ℚ :=
  Matrix.of fun i j => (C.cartan i j : ℚ) / C.d j

end Published3
