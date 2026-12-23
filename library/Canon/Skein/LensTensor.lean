/-
The skein module of a lens space as a balanced tensor product over the skein algebra of the torus.
-/
import Canon.Lemmas.Skein.LensSpace

/-!
# The skein module of a lens space as a balanced tensor product

A lens space `L(p, q)` is the union of two solid tori whose boundary tori are glued, with
orientation reversed, by an integer matrix `(a p; b q)` of determinant `-1`.  The skein algebra
of the torus acts on the skein module of a solid torus from the left.  The gluing turns this
into an action from the right on the module of the first solid torus, and Frohman and Gelca
describe the Kauffman bracket skein module of the lens space as the tensor product of the two
modules over the skein algebra of the torus: the tensor product over the ground ring divided by
the relations `(u · γ) ⊗ v = u ⊗ (γ • v)`.

## Main definitions

* `Skein.lensRightAction R A a b p q u γ`: the element `u · γ`.
* `Skein.lensBalancing R A a b p q`: the submodule spanned by the relations.
* `Skein.LensTensor R A a b p q`: the balanced tensor product.
* `Skein.LensTensor.mk R A a b p q`: the class of a tensor.
-/

namespace Skein

open QuantumTorus TensorProduct

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- How an element `γ` of the skein algebra of the torus acts from the right on an element `u`
of the module of the first solid torus, in a lens space glued by the matrix `(a p; b q)`: the
result `u · γ` is `g γ • u` for the action from the left, where `g` is the linear map of the
skein algebra of the torus given on the curves by the inverse matrix,
`(m, n)_T ↦ (-q m + p n, b m - a n)_T`.  So a curve `(a m + p n, b m + q n)_T` acts from the
right as the curve `(m, n)_T` acts from the left, when the determinant `a q - b p` is `-1`. -/
noncomputable def lensRightAction (a b p q : ℤ) (u : SolidTorusSkein R A)
    (γ : symmetricSubalgebra A detForm) : SolidTorusSkein R A :=
  torusGluing R A (-q) b p (-a) γ • u

/-- The submodule of the tensor product over the ground ring of the skein modules of two solid
tori spanned by the elements `(u · γ) ⊗ v - u ⊗ (γ • v)`, for all `u`, `v` and all elements `γ`
of the skein algebra of the torus, acting on the first factor from the right through the gluing
matrix `(a p; b q)` and on the second factor from the left. -/
noncomputable def lensBalancing (a b p q : ℤ) :
    Submodule R (SolidTorusSkein R A ⊗[R] SolidTorusSkein R A) :=
  Submodule.span R {t | ∃ (γ : symmetricSubalgebra A detForm) (u v : SolidTorusSkein R A),
    t = lensRightAction R A a b p q u γ ⊗ₜ[R] v - u ⊗ₜ[R] (γ • v)}

/-- The Kauffman bracket skein module of the lens space `L(p, q)` as a tensor product over the
skein algebra of the torus.  The lens space is the union of two solid tori glued along their
boundary tori by the matrix `(a p; b q)` of determinant `-1`.  The skein module of each solid
torus is a module from the left over the skein algebra of the torus, by pushing curves of the
boundary torus into the solid torus, and the gluing makes the module of the first solid torus a
module from the right: a curve `(a m + p n, b m + q n)_T` of the torus, acting from the right on
the class of the empty link, gives the class `x_{m,n}` of the curve `(m, n)_T`.  The skein
module of the lens space is the balanced tensor product of the two modules: the tensor product
over the ground ring divided by the span of all `(u · γ) ⊗ v - u ⊗ (γ • v)`, where `γ` runs
through the skein algebra of the torus.  In it `x_{m,n} ⊗ 1 = 1 ⊗ x_{am+pn, bm+qn}`.

See more: frohman-gelca-torus p.9
Convention: any commutative ring `R` and unit `A` stand for `ℂ` and the non-zero number `t`; the skein algebra of the torus is the symmetric part of the quantum torus and the module of the solid torus is `Skein.SolidTorusSkein`; the action from the right is written for all integers `a`, `b`, `p`, `q`, and is an action, with the stated effect of the curves, when `a q - b p = -1`, the only case the source has. -/
def LensTensor (a b p q : ℤ) : Type _ :=
  (SolidTorusSkein R A ⊗[R] SolidTorusSkein R A) ⧸ lensBalancing R A a b p q

noncomputable instance (a b p q : ℤ) : AddCommGroup (LensTensor R A a b p q) :=
  Submodule.Quotient.addCommGroup (lensBalancing R A a b p q)

noncomputable instance (a b p q : ℤ) : Module R (LensTensor R A a b p q) :=
  Submodule.Quotient.module (lensBalancing R A a b p q)

/-- The class in the balanced tensor product of an element of the tensor product over the ground
ring of the skein modules of the two solid tori: the quotient map. -/
noncomputable def LensTensor.mk (a b p q : ℤ) :
    SolidTorusSkein R A ⊗[R] SolidTorusSkein R A →ₗ[R] LensTensor R A a b p q :=
  (lensBalancing R A a b p q).mkQ

end Skein
