/-
The diagrams of permutations of coloured strands.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-!
# The diagrams of permutations of coloured strands

A permutation `w` of `n` places and a sequence `i` of `n` colours give a diagram of `n` strands in
the algebras `R(ν)` of Khovanov and Lauda: the strand with the colour `i a` runs from the place `a`
at the bottom to the place `w a` at the top, and two strands cross at most once.

## Main definitions

* `Published3.KLR.diagramDegree c i w`: the degree of this diagram.
* `Published3.KLR.IsMinimalDiagram i w`: no diagram with the same colours at the bottom and at the
  top has fewer crossings.
-/

namespace Published3.KLR

variable {I : Type*} {n : ℕ}

/-- The **degree of the diagram of the permutation `w`** on strands with the colours `i_1, …, i_n`,
in the algebras `R(ν)` of Khovanov and Lauda for a bilinear form `i · j` on the colours, given as
`c i j = i · j`. A crossing of two strands with the colours `i` and `j` has the degree `-i · j`, and
the strands that start at the places `a < b` cross just when `w a > w b`. So the degree is
`-∑ i_a · i_b`, the sum over the pairs `a < b` with `w a > w b`.

See more: standard textbooks -/
def diagramDegree (c : I → I → ℤ) (i : Fin n → I) (w : Equiv.Perm (Fin n)) : ℤ :=
  -∑ p : Fin n × Fin n with p.1 < p.2 ∧ w p.2 < w p.1, c (i p.1) (i p.2)

/-- The diagram of the permutation `w` on strands with the colours `i_1, …, i_n` is the **diagram
with the fewest crossings** among all diagrams with the same colours at the bottom and at the top:
two strands with the same colour never cross. In other words, `w` is increasing on the places of
each colour.

See more: khovanov-lauda-i p.19 -/
def IsMinimalDiagram (i : Fin n → I) (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b, a < b → i a = i b → w a < w b

end Published3.KLR
