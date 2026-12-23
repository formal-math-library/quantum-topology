/-
Invariant multilinear forms of a matrix corepresentation.
-/
import Canon.Published.Hopf.Comatrix
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Invariant forms of a matrix corepresentation

A finite-dimensional corepresentation of a bialgebra `A` with a basis `e` is given by a comatrix `v`
over `A`: the coaction sends `e j` to the sum of the `e i ⊗ v i j`.  On the `m`-th tensor power the
coefficient at two words in the basis is the product of the entries of `v` along them.  A
multilinear form is invariant if it is a map of comodules to the trivial corepresentation.

## Main definition

* `Published3.IsInvariantForm v g`: `g` is an invariant form of degree `m`.
-/

namespace Published3

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k A : Type*} [CommSemiring k] [Semiring A]
  [Bialgebra k A]

/-- A multilinear form of degree `m`, given by its values `g J` at the words `J` of basis vectors,
is an **invariant form** of the corepresentation of the bialgebra `A` with the matrix `v` if it is a
map of comodules from the `m`-th tensor power to the trivial corepresentation: for every word `J`
the sum of the `g I • (v (I 0) (J 0) * ⋯ * v (I (m - 1)) (J (m - 1)))` over all words `I` is
`g J • 1`.

Convention: the corepresentation is given by its matrix in a basis, and the ground ring is a commutative semiring.

Original citation: Montgomery, Hopf Algebras and Their Actions on Rings.
See more: standard notion (Bichon–Dubois-Violette, The quantum group of a preregular multilinear form,
arXiv:1210.5337, Section 4, Theorem 2 (hypothesis): coinvariants of a comodule; Koornwinder, General
Compact Quantum Groups, a Tutorial, arXiv:hep-th/9401114, Definition 1.22) -/
def IsInvariantForm (v : Matrix ι ι A) {m : ℕ} (g : (Fin m → ι) → k) : Prop :=
  Published.Hopf.IsComatrix k v ∧ ∀ J : Fin m → ι,
    ∑ I, g I • (List.ofFn fun p => v (I p) (J p)).prod = algebraMap k A (g J)

end Published3
