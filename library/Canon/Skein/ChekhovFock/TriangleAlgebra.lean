/-
The triangle algebra of Bonahon and Wong, by generators and relations.
-/
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.FreeAlgebra

/-!
# The triangle algebra

To build the Chekhov–Fock algebra of an ideal triangulation, Bonahon and Wong give every face a
copy of one small algebra, the *triangle algebra*. It has one invertible generator for each of
the three sides of the triangle, and the generators of two sides that follow each other
clockwise commute up to the factor `q ^ 2`.

This file has the algebra in the form in which the source gives it, by generators and relations:
the quotient of the free algebra on six letters, three for the generators and three for their
inverses. That it is the quantum torus of rank three which the library uses elsewhere
(`Skein.ChekhovFock` for a single triangle) is proved in the tests.

## Main definitions

* `Skein.ChekhovFockTriangleAlgebra R q`: the triangle algebra over `R` with parameter `q`.
* `Skein.ChekhovFockTriangleAlgebra.gen q k`: its generator for the side `k`, a unit.
-/

namespace Skein

/-- The defining relations of the triangle algebra, on the free algebra on the six letters
`Sum.inl k` and `Sum.inr k`, `k : Fin 3`. The letter `Sum.inl k` stands for the generator `X k`
and the letter `Sum.inr k` for its inverse: the products of the two letters of one `k`, in both
orders, are identified with `1`, and the product of the letters `Sum.inl k` and
`Sum.inl (k + 1)` with `q ^ 2` times their product in the other order. -/
def ChekhovFockTriangleAlgebra.Rel {R : Type*} [CommRing R] (q : Rˣ)
    (x y : FreeAlgebra R (Fin 3 ⊕ Fin 3)) : Prop :=
  (∃ k : Fin 3, x = FreeAlgebra.ι R (Sum.inl k) * FreeAlgebra.ι R (Sum.inr k) ∧ y = 1) ∨
    (∃ k : Fin 3, x = FreeAlgebra.ι R (Sum.inr k) * FreeAlgebra.ι R (Sum.inl k) ∧ y = 1) ∨
    ∃ k : Fin 3, x = FreeAlgebra.ι R (Sum.inl k) * FreeAlgebra.ι R (Sum.inl (k + 1)) ∧
      y = ((q ^ 2 : Rˣ) : R) •
        (FreeAlgebra.ι R (Sum.inl (k + 1)) * FreeAlgebra.ι R (Sum.inl k))

/-- The *triangle algebra* of an ideal triangle, over a commutative ring `R` with a unit `q`:
the `R`-algebra with three generators `X 0`, `X 1`, `X 2` and their inverses, subject to

`X 0 * X 1 = q ^ 2 • (X 1 * X 0)`, `X 1 * X 2 = q ^ 2 • (X 2 * X 1)` and
`X 2 * X 0 = q ^ 2 • (X 0 * X 2)`,

that is `X k * X (k + 1) = q ^ 2 • (X (k + 1) * X k)` for the three `k : Fin 3`. The generator
`X k` belongs to the side `k` of the triangle, the three sides being numbered in the order in
which one meets them going clockwise around the triangle.

It is defined as the quotient of the free algebra on six letters, one for every generator and
one for its inverse, by the relations `ChekhovFockTriangleAlgebra.Rel q`.

See more: standard; bonahon-wong-quantum-traces p.6
Convention: the sides of the triangle are numbered `0, 1, 2` clockwise, where the source writes `1, 2, 3`; `R` is any commutative ring and `q` any unit of it, where the source has the complex numbers and `q ≠ 0`. -/
@[implicit_reducible]
def ChekhovFockTriangleAlgebra (R : Type*) [CommRing R] (q : Rˣ) : Type _ :=
  RingQuot (ChekhovFockTriangleAlgebra.Rel q)

namespace ChekhovFockTriangleAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- The ring structure of the triangle algebra: that of the quotient of the free algebra. -/
instance instRing : Ring (ChekhovFockTriangleAlgebra R q) :=
  RingQuot.instRing _

/-- The `R`-algebra structure of the triangle algebra: that of the quotient of the free
algebra. -/
instance instAlgebra : Algebra R (ChekhovFockTriangleAlgebra R q) :=
  RingQuot.instAlgebra _

/-- The generator `X k` of the triangle algebra that belongs to the side `k` of the triangle, as
a unit of the algebra: the class of the letter `Sum.inl k`, whose inverse is the class of the
letter `Sum.inr k`. -/
noncomputable def gen (q : Rˣ) (k : Fin 3) : (ChekhovFockTriangleAlgebra R q)ˣ where
  val := RingQuot.mkAlgHom R (Rel q) (FreeAlgebra.ι R (Sum.inl k))
  inv := RingQuot.mkAlgHom R (Rel q) (FreeAlgebra.ι R (Sum.inr k))
  val_inv := (map_mul (RingQuot.mkAlgHom R (Rel q)) _ _).symm.trans
    ((RingQuot.mkAlgHom_rel R (s := Rel q) (Or.inl ⟨k, rfl, rfl⟩)).trans (map_one _))
  inv_val := (map_mul (RingQuot.mkAlgHom R (Rel q)) _ _).symm.trans
    ((RingQuot.mkAlgHom_rel R (s := Rel q) (Or.inr (Or.inl ⟨k, rfl, rfl⟩))).trans (map_one _))

end ChekhovFockTriangleAlgebra

end Skein
