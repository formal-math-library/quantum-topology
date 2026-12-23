/-
The Kaplansky trace of a matrix over a group ring.
-/
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The Kaplansky trace

The coefficient of the neutral element is a trace on a group ring `k[G]`, and so on the square
matrices over `k[G]`.  On an idempotent matrix it measures the size of the projective module that
is its image.

## Main definition

* `Published3.kaplanskyTrace A`: the Kaplansky trace of the square matrix `A`.
-/

namespace Published3

variable {n k G : Type*} [Fintype n] [Semiring k] [Group G]

/-- The **Kaplansky trace** of a square matrix `A` over the group ring `k[G]`: the coefficient of
the neutral element of `G` in the sum of the diagonal entries of `A`.

Original citation: Kaplansky, Fields and Rings.
See more: standard notion (Berrick, Chatterji and Mislin, Homotopy idempotents on manifolds and Bass'
conjectures, §2; Druţu, Kapovich, Geometric Group Theory) -/
noncomputable def kaplanskyTrace (A : Matrix n n (MonoidAlgebra k G)) : k :=
  A.trace.coeff 1

end Published3
