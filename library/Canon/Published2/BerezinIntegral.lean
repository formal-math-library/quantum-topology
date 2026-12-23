/-
The Berezin integral on an exterior algebra.
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating

/-!
# The Berezin integral

A function of `n` anticommuting variables is an element of the exterior algebra of a free module
with `n` ordered basis vectors.  Its Berezin integral is the coefficient of the product of all the
variables.

## Main definition

* `Published2.berezinIntegral b`: the Berezin integral over the variables `b 0, …, b (n - 1)`.
-/

namespace Published2

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

/-- The **Berezin integral** over the anticommuting variables `b 0, …, b (n - 1)`, a basis of the
module `M`: the linear form on the exterior algebra of `M` which gives the coefficient of
`b 0 ∧ ⋯ ∧ b (n - 1)`.  It is zero on products of fewer than `n` vectors of `M`, and its value on
the product of `n` vectors is the determinant of the vectors in the basis.

See more: standard textbooks
Convention: the variables are integrated so that `b 0 ∧ ⋯ ∧ b (n - 1)` has the integral 1; a renumbering of them changes the integral by the sign of the permutation. -/
noncomputable def berezinIntegral (b : Module.Basis (Fin n) R M) : ExteriorAlgebra R M →ₗ[R] R :=
  ExteriorAlgebra.liftAlternating (Pi.single n b.det)

end Published2
