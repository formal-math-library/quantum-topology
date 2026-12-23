/-
The cyclotomic ground ring of the integral SO(3) theory.
-/
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The ground ring of the integral `SO(3)` theory

Gilmer and Masbaum define integral lattices in the spaces of the `SO(3)` theory at an odd prime
`p` over the ring of integers of a cyclotomic field: `ℤ[ζ]` for `p ≡ 3 (mod 4)` and
`ℤ[ζ, i] = ℤ[ζ_{4p}]` for `p ≡ 1 (mod 4)`, where `ζ = A²` for the parameter `A` of the skein
relations, a primitive `2p`-th root of unity.

## Main definitions

* `WRT.integralRing p A`: the ring `O_p`, as a subring of the complex numbers.
* `WRT.coefficientField p A`: its field of fractions inside the complex numbers.
-/

noncomputable section

namespace WRT

/-- The ring `O_p` of the integral `SO(3)` theory, inside the complex numbers.  Here `A` is the
parameter of the skein relations and `ζ = A²` is a primitive `p`-th root of unity; the ring is
`ℤ[ζ]` when `p ≡ 3 (mod 4)` and `ℤ[ζ, i]`, which is `ℤ[ζ_{4p}]`, when `p ≡ 1 (mod 4)`.

See more: gilmer-masbaum-integral-lattices-tqft p.1
Convention: `ζ` is adjoined only when `A²` is a primitive `p`-th root of unity; at an `A` or `p` outside the source's domain (odd primes) the same formula stands as a default, so that an unsuitable `A` gives `ℤ` or `ℤ[i]`. -/
def integralRing (p : ℕ) (A : ℂˣ) : Subring ℂ :=
  Subring.closure
    {z | z = (A : ℂ) ^ 2 ∧ z ∈ primitiveRoots p ℂ ∨ z = Complex.I ∧ p % 4 = 1}

/-- The field of fractions of `O_p` inside the complex numbers: the field of coefficients of the
`SO(3)` theory.

See more: gilmer-masbaum-integral-lattices-tqft p.1 -/
def coefficientField (p : ℕ) (A : ℂˣ) : Subfield ℂ :=
  Subfield.closure (integralRing p A : Set ℂ)

end WRT
