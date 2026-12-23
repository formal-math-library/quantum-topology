/-
The eigenvalues of a circle around parallel strands in the Kauffman bracket.
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Units

/-!
# The eigenvalues of the encircling circle

In the skein theory of the Kauffman bracket an unknotted circle placed around `k` parallel strands
multiplies them by a scalar, up to skeins which pass through the disc of the circle in fewer than
`k` points.  The Jones–Wenzl idempotent on `k` strands is an eigenvector with this scalar as
eigenvalue.

## Main definitions

* `Published2.KauffmanBracket.encirclingValue A k`: the scalar `-A ^ (2 k + 2) - A ^ (-2 k - 2)`.
-/

namespace Published2

namespace KauffmanBracket

variable {R : Type*} [CommRing R]

/-- The scalar `λ_k = -(A ^ (2 k + 2) + A ^ (-2 k - 2))` by which, in the skein theory of the
**Kauffman bracket** at the unit `A`, a **circle around `k` strands** acts on the part of a skein
which passes through the disc of the circle in `k` points and not in fewer.

See more: le-roots-of-unity p.7 -/
def encirclingValue (A : Rˣ) (k : ℕ) : R :=
  -((A : R) ^ (2 * k + 2) + ((A⁻¹ : Rˣ) : R) ^ (2 * k + 2))

end KauffmanBracket

end Published2
