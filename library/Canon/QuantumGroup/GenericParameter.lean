import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Generic parameters and parameters that are not roots of unity

A ring homomorphism out of the Laurent polynomials `ℤ[q ^ (± 1 / d)]`, the variable standing for
`q ^ (1 / d)`, specialises the parameter of a quantum group to the target ring. The parameter is
generic when the target is the field of rational functions in `q ^ (1 / d)`, and not a root of
unity when it is generic, or when the target is the field of complex numbers and no nonzero power
of `q` is `1`.

## Main definitions

* `QuantumGroup.IsGenericParameter φ`: the parameter of `φ` is generic.
* `QuantumGroup.IsNotRootOfUnity d φ`: the parameter of `φ` is not a root of unity.
-/

namespace QuantumGroup

open LaurentPolynomial

variable {k : Type*} [CommRing k]

/-- The parameter of the ring homomorphism `φ` from `ℤ[q ^ (± 1 / d)]` to `k` is *generic*: `k`
is the field `ℚ(q ^ (1 / d))` of rational functions, and `φ` is the canonical inclusion, so some
ring isomorphism from `k` to that field sends the image of `q ^ (1 / d)` to the indeterminate.

See more: gjs-finiteness-skein-modules p.9
See more: gjs-finiteness-skein-modules p.9
Convention: the variable of the Laurent polynomials stands for `q ^ (1 / d)`, whose field of rational functions does not otherwise depend on `d`; being the field is read as being isomorphic to it compatibly with the homomorphism. -/
def IsGenericParameter (φ : LaurentPolynomial ℤ →+* k) : Prop :=
  ∃ e : k ≃+* RatFunc ℚ, e (φ (T 1)) = RatFunc.X

/-- The parameter `q` of the ring homomorphism `φ` from `ℤ[q ^ (± 1 / d)]` to `k`, the image of
the `d`-th power of the variable, is *not a root of unity*: either it is generic, or `k` is the
field of complex numbers and `q ^ l ≠ 1` for every integer `l ≠ 0`.

See more: gjs-finiteness-skein-modules p.9
See more: gjs-finiteness-skein-modules p.9
Convention: the variable of the Laurent polynomials stands for `q ^ (1 / d)`, with `d` positive; being the field `ℂ` is read as being isomorphic to it as a ring. Over other rings, as `ℚ` with `q = 2`, the source's phrase does not apply. -/
def IsNotRootOfUnity (d : ℕ+) (φ : LaurentPolynomial ℤ →+* k) : Prop :=
  IsGenericParameter φ ∨
    ∃ e : k ≃+* ℂ, ∀ l : ℤ, l ≠ 0 → e (φ (T (d : ℤ))) ^ l ≠ 1

end QuantumGroup
