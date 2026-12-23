/-
Generic matrices and the values of words at them.
-/
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Generic matrices

Let `I` be a set of letters. The generic `n × n` matrices `A_i`, one for each letter `i`, have
independent variables `x^i_{jk}` as their entries, so every family of `n × n` matrices indexed by
the letters is obtained from them by giving values to the variables. The invariants of several
matrices under simultaneous conjugation are the polynomials in the traces of the products of
generic matrices, one product for each word in the letters.

## Main definitions

* `Published.InvariantTheory.genericMatrix n R i`: the generic matrix `A_i`.
* `Published.InvariantTheory.wordMatrix n R`: the homomorphism that sends the word `i₁ i₂ ⋯ i_k` to
  the product `A_{i₁} A_{i₂} ⋯ A_{i_k}`.
-/

namespace Published.InvariantTheory

variable {I : Type*} (n R : Type*) [CommSemiring R]

/-- The *generic `n × n` matrix* `A_i` attached to the letter `i`: its entry at `(j, k)` is the
variable `x^i_{jk}` of the polynomial ring over `R` in the variables `x^i_{jk}`, one for each
letter `i` and each pair `(j, k)` of indices.

See more: sikora-sln-character-varieties-graphs p.18
Convention: rows and columns are indexed by an arbitrary set `n`, and `R` is any commutative semiring. -/
noncomputable def genericMatrix (i : I) : Matrix n n (MvPolynomial (I × n × n) R) :=
  Matrix.of fun j k => MvPolynomial.X (i, j, k)

/-- The *value of a word at the generic matrices*: the homomorphism from the free monoid on the
letters to the monoid of matrices under multiplication that sends the letter `i` to the generic
matrix `A_i`, and so the word `i₁ i₂ ⋯ i_k` to the product `A_{i₁} A_{i₂} ⋯ A_{i_k}` in the same
order.

See more: sikora-sln-character-varieties-graphs p.18
Convention: this is the source's homomorphism `π` on the monomials in the letters, without traces. -/
noncomputable def wordMatrix [Fintype n] [DecidableEq n] :
    FreeMonoid I →* Matrix n n (MvPolynomial (I × n × n) R) :=
  FreeMonoid.lift (genericMatrix n R)

end Published.InvariantTheory
