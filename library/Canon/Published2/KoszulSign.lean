/-
The Koszul sign of a permutation of homogeneous elements.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The Koszul sign of a permutation

When two homogeneous elements of degrees `a` and `b` are exchanged in a formula of graded algebra,
the formula gets the sign `(-1) ^ (a b)`.  So a permutation of several elements costs one such sign
for each pair of elements whose order it reverses.

## Main definition

* `Published2.KoszulSign.permSign e d`: the Koszul sign of a permutation of elements of the degrees
  `d`.
-/

namespace Published2.KoszulSign

/-- The **Koszul sign** of a permutation of homogeneous elements: the product of the signs
`(-1) ^ (d i * d j)` over the pairs of elements `i` and `j` that change their order, where `d i` is
the degree of the element `i`.  The first order of the elements is the order of the type `ι`; in the
second one the element `i` stands at the place `e i`.

See more: loday-vallette-algebraic-operads p.313
Convention: the elements and the places are numbered by two linearly ordered sets, so that a permutation `σ` of `1, …, n` is the case `e = σ`, with the element `i` moved to the place `σ i`. -/
def permSign {ι κ : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder κ] (e : ι ≃ κ) (d : ι → ℤ) :
    ℤˣ :=
  ∏ i, ∏ j, if i < j ∧ e j < e i then (d i * d j).negOnePow else 1

end Published2.KoszulSign
