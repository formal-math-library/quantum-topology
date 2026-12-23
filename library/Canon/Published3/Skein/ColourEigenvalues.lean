/-
The scalars by which a twist and a small circle act on a coloured strand.
-/
import Mathlib.Algebra.Ring.Units

/-!
# Eigenvalues of the Kauffman bracket colours

In Kauffman bracket skein theory with the variable `A`, a strand of the colour `n` carries the
`n`-th Jones–Wenzl idempotent; when it is closed up, it carries the `n`-th Chebyshev polynomial of
its core.  A full twist of such a strand and a small circle around it can both be removed at the
price of a scalar.

## Main definitions

* `Published3.Skein.twistEigenvalue A n`: the scalar of a full right-handed twist.
* `Published3.Skein.circleEigenvalue A n`: the scalar of a circle around the strand.
-/

namespace Published3.Skein

/-- The *twist eigenvalue* `μ_n = (-1) ^ n * A ^ (n ^ 2 + 2 * n)` of the colour `n`, for the
variable `A` of the Kauffman bracket: a strand of this colour with a full right-handed twist, the
same as a positive curl, is `μ_n` times the strand without it.  The formula is used for every
element `A` of a commutative ring; in skein theory `A` is invertible.

See more: gmw-integral-bases-tqft p.5
See more: wong-quantum-invariants-can p.4 -/
def twistEigenvalue {R : Type*} [CommRing R] (A : R) (n : ℕ) : R :=
  (-1) ^ n * A ^ (n ^ 2 + 2 * n)

/-- The *circle eigenvalue* `λ_n = -(A ^ (2 * n + 2) + A ^ (-2 * n - 2))` of the colour `n`, for the
invertible variable `A` of the Kauffman bracket: a strand of this colour with a circle around it is
`λ_n` times the strand without the circle.  The number `λ_0` is the value of a circle alone.  The
formula is used for every integer `n`; colours are natural numbers.

See more: le-roots-of-unity p.3
See more: le-roots-of-unity p.8 -/
def circleEigenvalue {R : Type*} [CommRing R] (A : Rˣ) (n : ℤ) : R :=
  -(((A ^ (2 * n + 2) : Rˣ) : R) + ((A ^ (-2 * n - 2) : Rˣ) : R))

end Published3.Skein
