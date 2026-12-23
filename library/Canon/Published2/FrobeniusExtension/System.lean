import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Frobenius extensions of rings

A ring extension `A/S` is a Frobenius extension when there is a map `E : A → S` of
`S`-`S`-bimodules with a finite pair of dual bases: for `S` a field these are the
finite-dimensional Frobenius algebras, and for a subfactor of finite index `E` is the conditional
expectation.

## Main definitions

* `Published2.FrobeniusSystem f`: a bimodule map with dual bases, for the ring extension given by
  the homomorphism `f`.
* `Published2.IsFrobeniusExtension f`: such a system exists.
-/

namespace Published2

variable {k S A : Type*} [CommRing k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]

/-- A **Frobenius system** `(E, x, y)` of the ring extension `A/S` given by the homomorphism
`f : S → A`. It consists of

* a map `E : A → S` of `S`-`S`-bimodules: `E (s a t) = s (E a) t` for `s`, `t` in `S`;
* finitely many elements `x i` and `y i` of `A`, the dual bases of `E`, with
  `∑ i, x i * E (y i * a) = a = ∑ i, E (a * x i) * y i` for every `a` in `A`.

See more: muger-subfactors-categories-i p.39
Convention: the extension is a homomorphism `f` of algebras over a commutative ring `k`, not asked to be injective; for `k = ℤ` it is any homomorphism of rings, and the inclusion of a subring is a case. The index set is `Fin n`. -/
structure FrobeniusSystem (f : S →ₐ[k] A) where
  /-- The map `E : A → S`. -/
  E : A →ₗ[k] S
  /-- `E` is a map of `S`-`S`-bimodules. -/
  map_mul_mul (s : S) (a : A) (t : S) : E (f s * a * f t) = s * E a * t
  /-- The number of elements of each of the dual bases. -/
  n : ℕ
  /-- The elements `x i`. -/
  x : Fin n → A
  /-- The elements `y i`. -/
  y : Fin n → A
  /-- Every `a` is `∑ i, x i * E (y i * a)`. -/
  sum_mul_map (a : A) : ∑ i, x i * f (E (y i * a)) = a
  /-- Every `a` is `∑ i, E (a * x i) * y i`. -/
  sum_map_mul (a : A) : ∑ i, f (E (a * x i)) * y i = a

/-- The ring extension `A/S` given by the homomorphism `f : S → A` is a **Frobenius extension**:
it has a Frobenius system.

See more: muger-subfactors-categories-i p.39
Convention: as for `FrobeniusSystem`, the extension is a homomorphism of algebras over a commutative ring. -/
def IsFrobeniusExtension (f : S →ₐ[k] A) : Prop :=
  Nonempty (FrobeniusSystem f)

end Published2
