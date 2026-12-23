import Canon.Skein.SolidTorus
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The skein module of a lens space as a tensor product

The lens space `L(p, q)` is the union of two solid tori glued along their boundary tori by the
matrix `(a p; b q)` of determinant `-1`.  Following Frohman and Gelca, its Kauffman bracket skein
module is the tensor product of the skein modules of the two solid tori over the skein algebra of
the torus, where a curve `(m, n)_T` pushed into the first solid torus is the curve
`(a m + p n, b m + q n)_T` pushed into the second.

## Main definitions

* `Skein.LensSkein R A a b p q`: the tensor product.
* `Skein.LensSkein.mk R A a b p q`: the class of a tensor.
* `Skein.LensSkein.corePow R A a b p q k`: the class `1 ⊗ αᵏ`.
-/

namespace Skein

open QuantumTorus TensorProduct

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The relations that make the tensor product over `R` of two copies of the skein module of the
solid torus into the tensor product over the skein algebra of the torus, for the gluing matrix
`(a p; b q)`: the curve `(m, n)_T` acting on the first factor is identified with the curve
`(a m + p n, b m + q n)_T` acting on the second. -/
noncomputable def lensRelations (a b p q : ℤ) :
    Submodule R (SolidTorusSkein R A ⊗[R] SolidTorusSkein R A) :=
  Submodule.span R {t | ∃ (m n : ℤ) (x y : SolidTorusSkein R A),
    t = (threaded A detForm (m, n) • x) ⊗ₜ[R] y
      - x ⊗ₜ[R] (threaded A detForm (a * m + p * n, b * m + q * n) • y)}

/-- The Kauffman bracket skein module of the lens space `L(p, q)`, the union of two solid tori
glued by the matrix `(a p; b q)`, in the presentation of Frohman and Gelca: the tensor product of
the skein modules of the two solid tori over the skein algebra of the torus, a curve `(m, n)_T`
pushed into the first solid torus being the curve `(a m + p n, b m + q n)_T` pushed into the
second, `((m, n)_T • x) ⊗ y = x ⊗ ((a m + p n, b m + q n)_T • y)`.  In particular
`x_{m,n} ⊗ 1 = 1 ⊗ x_{am+pn, bm+qn}` for the images `x_{m,n}` of `(m, n)_T` in the solid torus.

Convention: the object defined is the tensor product of the display, with the tensor product structure stated there; any commutative ring `R` and unit `A` stand for `ℂ` and `t`; the matrix `(a p; b q)` is meant to have determinant `-1`, and nothing is claimed for other integers.

See more: frohman-gelca-torus p.9 -/
def LensSkein (a b p q : ℤ) : Type _ :=
  (SolidTorusSkein R A ⊗[R] SolidTorusSkein R A) ⧸ lensRelations R A a b p q

noncomputable instance (a b p q : ℤ) : AddCommGroup (LensSkein R A a b p q) :=
  Submodule.Quotient.addCommGroup (lensRelations R A a b p q)

noncomputable instance (a b p q : ℤ) : Module R (LensSkein R A a b p q) :=
  Submodule.Quotient.module (lensRelations R A a b p q)

/-- The class in the skein module of the lens space of an element of the tensor product over the
ground ring of the skein modules of the two solid tori: the quotient map. -/
noncomputable def LensSkein.mk (a b p q : ℤ) :
    SolidTorusSkein R A ⊗[R] SolidTorusSkein R A →ₗ[R] LensSkein R A a b p q :=
  Submodule.mkQ (lensRelations R A a b p q)

/-- The class `1 ⊗ αᵏ` in the skein module of the lens space: the empty link in the first solid
torus and `k` parallel copies of the core `α` of the second one, `αᵏ` being the class of
`(1, 0)_T ^ k`.

Convention: `α` is the class of the longitude `(1, 0)_T`; the meridian `(0, 1)_T` is a scalar.

See more: frohman-gelca-torus p.9 -/
noncomputable def LensSkein.corePow (a b p q : ℤ) (k : ℕ) : LensSkein R A a b p q :=
  LensSkein.mk R A a b p q
    (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A (threaded A detForm (1, 0) ^ k))

end Skein
