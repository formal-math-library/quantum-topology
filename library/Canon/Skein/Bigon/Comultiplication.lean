/-
The comultiplication of the stated skein algebra of the bigon, with values in the tensor product
of two copies of the algebra.
-/
import Canon.Skein.Bigon

/-!
# The comultiplication of the stated skein algebra of the bigon

Cutting the bigon along an ideal arc that joins its two ideal points gives two bigons, and the
splitting homomorphism of this cut is a homomorphism of algebras `Δ` from the stated skein
algebra `S(B)` of the bigon to `S(B) ⊗ S(B)`: the comultiplication of `S(B)`.

In `Canon.Skein.Bigon` the splitting homomorphism of the cut has its values in the tensor
product indexed by the two halves, `⨂[R] _ : Fin 2, S(B)` (`Skein.Bigon.IsCoproduct`).  Here it
is read in the tensor product `S(B) ⊗[R] S(B)` of two factors, the left half first.

## Main definitions

* `Skein.Bigon.IsComultiplication.pair R A`: the homomorphism of algebras from `A ⊗[R] A` to the
  tensor product of two copies of `A` indexed by `Fin 2`, with `x ⊗ y ↦ x ⊗ y`, the first factor
  at the index `0`.
* `Skein.Bigon.IsComultiplication R r Δ`: the homomorphism of algebras `Δ` from the stated skein
  algebra of the bigon to the tensor product of two copies of it is the comultiplication.
-/

open scoped Manifold TensorProduct
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- The homomorphism of algebras from the tensor product `A ⊗[R] A` of two copies of an algebra
`A` to the tensor product of two copies of `A` indexed by `Fin 2`, which sends `x ⊗ y` to the
pure tensor with `x` at the index `0` and `y` at the index `1`: the first factor goes to the
index `0`. -/
def IsComultiplication.pair (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    A ⊗[R] A →ₐ[R] ⨂[R] _ : Fin 2, A :=
  Algebra.TensorProduct.lift
    (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Fin 2 => A) 0)
    (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Fin 2 => A) 1)
    fun x y => by
      rw [commute_iff_eq, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
        PiTensorProduct.tprod_mul_tprod, PiTensorProduct.tprod_mul_tprod,
        MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply,
        (Pi.mulSingle_commute (f := fun _ : Fin 2 => A) (show (0 : Fin 2) ≠ 1 by decide) x y).eq]

/-- The comultiplication of the stated skein algebra `S(B)` of the bigon, as a property of a
homomorphism of algebras `Δ` from `S(B)` to `S(B) ⊗ S(B)`: read in the tensor product indexed
by the two halves of the bigon, `Δ` is the splitting homomorphism for the cut of the bigon along
its middle line, the ideal arc that joins its two ideal points and is parallel to the right
edge (`Skein.Bigon.IsCoproduct`).  The cut gives two bigons, the left half and the right half,
each identified with the bigon; the first tensor factor is the algebra of the left half and the
second that of the right half.  So `Δ` sends the class of a stated tangle that is vertically
transverse to the middle line to the sum, over the states at the points where the tangle meets
the middle line, of the class of its left piece tensor the class of its right piece, with these
states on the cut.

See more: costantino-le-stated-skein p.20
See more: costantino-le-stated-skein p.21
See more: costantino-le-stated-skein p.20
See more: costantino-le-stated-skein p.21
Convention: the bigon is the strip `Icc 0 1 × ℝ`, cut along its middle line; the left half is the first tensor factor; the comultiplication is given as a property of a homomorphism, which an isomorphism with the quantum coordinate ring makes unique, its existence being the splitting theorem. -/
def IsComultiplication (R : Type*) [CommRing R] (r : Rˣ)
    (Δ : StatedSkein orientation R r →ₐ[R]
      StatedSkein orientation R r ⊗[R] StatedSkein orientation R r) : Prop :=
  IsCoproduct R r ((IsComultiplication.pair R (StatedSkein orientation R r)).comp Δ)

end Bigon

end Skein
