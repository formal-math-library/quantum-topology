/-
Quantum bangles, bands and bracelets of an element of a ring, and positive bases of algebras over
the Laurent polynomials.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Quantum bangles, bands and bracelets

A simple loop `L` on a surface with marked points on its boundary has a class `⟨L⟩` in the
quantum skein algebra of the surface.  Three families of elements of this algebra are attached
to `L`: the powers of `⟨L⟩` and the values at `⟨L⟩` of the two families of Chebyshev
polynomials with integer coefficients.  All three are given here for an element `z` of an
arbitrary ring, the class of a loop being the case of the sources.

## Main definitions

* `Kauffman.quantumBangle z k`: the `k`-th quantum bangle `z ^ k`.
* `Kauffman.quantumBand z k`: the `k`-th quantum band `U_k(z)`.
* `Kauffman.quantumBracelet z k`: the `k`-th quantum bracelet `T_k(z)`.
* `Module.Basis.IsLaurentPositive b`: the basis `b` of an algebra over the Laurent polynomials
  `ℤ[q, q⁻¹]` is positive.
-/

open scoped LaurentPolynomial

namespace Kauffman

variable {A : Type*} [Ring A]

/-- The `k`-th *quantum bangle* `Bang_k` of an element `z` of a ring: the power `z ^ k`.  For the
class `z = ⟨L⟩` of a simple loop `L` in the quantum skein algebra of a surface this is the class
of `k` parallel copies of `L`.

See more: thurston-positive-basis-skein p.6
See more: thurston-positive-basis-skein p.5
Convention: given for an element of any ring, the case of the source being the class of a simple loop in the quantum skein algebra; for `k = 0` the value is `1`. -/
def quantumBangle (z : A) (k : ℕ) : A :=
  z ^ k

/-- The `k`-th *quantum band* `Band_k` of an element `z` of a ring: the value `U_k(z)` at `z` of
the Chebyshev polynomial of the second kind with integer coefficients, normalised by `U_0 = 1`,
`U_1 = X` and `U_n = X U_(n-1) - U_(n-2)`.  In the sources `z = ⟨L⟩` is the class of a simple
loop `L` in the quantum skein algebra of a surface.

See more: thurston-positive-basis-skein p.6
See more: thurston-positive-basis-skein p.5
Convention: given for an element of any ring, the case of the source being the class of a simple loop in the quantum skein algebra; `U_k` is `Polynomial.Chebyshev.S ℤ k` of Mathlib. -/
noncomputable def quantumBand (z : A) (k : ℕ) : A :=
  Polynomial.aeval z (Polynomial.Chebyshev.S ℤ k)

/-- The `k`-th *quantum bracelet* `Brac_k` of an element `z` of a ring: the value `T_k(z)` at `z`
of the Chebyshev polynomial of the first kind with integer coefficients in the normalisation of
skein theory, `T_0 = 2`, `T_1 = X` and `T_n = X T_(n-1) - T_(n-2)`.  In the sources `z = ⟨L⟩` is
the class of a simple loop `L` in the quantum skein algebra of a surface.

See more: thurston-positive-basis-skein p.6
See more: thurston-positive-basis-skein p.5
Convention: given for an element of any ring, the case of the source being the class of a simple loop in the quantum skein algebra; `T_k` is `Polynomial.Chebyshev.C ℤ k` of Mathlib, so that `T_0 = 2`. -/
noncomputable def quantumBracelet (z : A) (k : ℕ) : A :=
  Polynomial.aeval z (Polynomial.Chebyshev.C ℤ k)

end Kauffman

/-- A basis `b` of an algebra `A` over the ring `ℤ[q, q⁻¹]` of Laurent polynomials is *positive*
when all its structure constants are Laurent polynomials with nonnegative coefficients: for all
indices `i`, `j`, `k`, every coefficient of the coordinate of the product `b i * b j` along
`b k` is nonnegative.

See more: thurston-positive-basis-skein p.6
See more: thurston-positive-basis-skein p.5
Convention: the ring `ℤ[q, q⁻¹]` is `ℤ[T;T⁻¹]` of Mathlib, the variable `q` being `T`. -/
def Module.Basis.IsLaurentPositive {ι A : Type*} [Ring A] [Algebra ℤ[T;T⁻¹] A]
    (b : Module.Basis ι ℤ[T;T⁻¹] A) : Prop :=
  ∀ i j k n, 0 ≤ (b.repr (b i * b j) k).coeff n
