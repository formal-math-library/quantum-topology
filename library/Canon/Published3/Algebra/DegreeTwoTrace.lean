import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Ring.Invertible

/-!
# Traces of degree two

A Cayley–Hamilton algebra of degree two, in the sense of Procesi, is an algebra with a trace in
which every element is a root of the characteristic polynomial that its trace and the trace of its
square determine, as a `2 × 2` matrix is.  The trace has its values in the centre of the algebra.

## Main definition

* `Published3.IsDegreeTwoTrace t`: the algebra with the trace `t` is a Cayley–Hamilton algebra of
  degree two.
-/

namespace Published3

variable {k A : Type*} [CommRing k] [Invertible (2 : k)] [Ring A] [Algebra k A]

/-- The linear map `t` from the algebra `A` over `k` to itself is a **trace of degree two**: with
`t` the algebra `A` is a Cayley–Hamilton algebra of degree two.  The conditions are those satisfied
by the trace of `2 × 2` matrices over a commutative ring, whose values are scalar matrices.  Here
`2` is invertible in `k`.

See more: standard notion (Procesi, A formal inverse to the Cayley–Hamilton theorem, J. Algebra 107, 1987) -/
structure IsDegreeTwoTrace (t : A →ₗ[k] A) : Prop where
  /-- The values of the trace are central. -/
  commute (a b : A) : Commute (t a) b
  /-- The trace of a product does not depend on the order of the factors. -/
  map_mul_comm (a b : A) : t (a * b) = t (b * a)
  /-- The trace is linear over its values. -/
  map_trace_mul (a b : A) : t (t a * b) = t a * t b
  /-- The trace of the identity is the degree. -/
  map_one : t 1 = 2
  /-- Every element `a` is a root of the polynomial `X² - t(a) X + (t(a)² - t(a²)) / 2`. -/
  cayley_hamilton (a : A) : a ^ 2 - t a * a + (⅟2 : k) • (t a ^ 2 - t (a ^ 2)) = 0

end Published3
