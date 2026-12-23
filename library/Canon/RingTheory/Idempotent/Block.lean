import Canon.RingTheory.Idempotent.Lifting
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.LocalRing.Defs

/-- An element `e` of a ring `A` is a *central idempotent* if it is idempotent, `e * e = e`, and it
lies in the centre `Z(A)`, so that `a * e = e * a` for every `a ∈ A`. Idempotents of a
noncommutative ring need not be central: the matrix unit `E₁₁` of `M₂(k)` is idempotent but
does not commute with `E₁₂`. The element `1 - e` is then also a central idempotent, and `A`
splits as the product of the rings `e A` and `(1 - e) A`.

See more: Webb, *A Course in Finite Group Representation Theory*, p. 41, prose.
Catalogue: rt-def-central-idempotent-element. -/
def IsCentralIdempotentElem {A : Type*} [Ring A] (e : A) : Prop :=
  IsIdempotentElem e ∧ e ∈ Subring.center A
