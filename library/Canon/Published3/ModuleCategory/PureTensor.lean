/-
Pure tensors in the balanced tensor product of two module categories.
-/
import Canon.Lemmas.TensorCat.Dual.CompositeModel

/-!
# Pure tensors of module categories

Let a monoidal category `B` act on `M` from the right and on `N` from the left, and let `N` have
internal Homs out of an object `q`.  The right modules in `M` over the algebra `Hom(q, q)` are a
model of the balanced tensor product of `M` and `N` over `B`, when `q` is a projective generator of
`N`.  This file has the pure tensors of this model.

## Main definition

* `Published3.pureTensor ih`: the functor of two variables `(m, n) ↦ m ⊠ n`.
-/

namespace Published3

open CategoryTheory MonoidalCategory TensorCat
open scoped MonoidalLeftAction MonoidalRightAction

universe v u

variable {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B]
  {M : Type (max u v)} [Category.{v} M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [MonoidalLeftAction B N] {q : N}

/-- The **pure tensor** `m ⊠ n` in the balanced tensor product of a right module category `M` and a
left module category `N` over the monoidal category `B`, as a functor of the two objects.

The balanced tensor product is given by its model: its objects are the objects of `M` with a right
action of the algebra `S = Hom(q, q)` of internal endomorphisms of an object `q` of `N`, that is
the algebras over the monad `m ↦ m ⊙ᵣ S`. The pure tensor `m ⊠ n` is the object `m ⊙ᵣ Hom(q, n)`,
on which `S` acts through the composition `Hom(q, n) ⊗ Hom(q, q) ⟶ Hom(q, n)` of internal Homs.

Convention: internal Homs `ih` out of `q` are given; the modules in `M` over `S` are the balanced tensor product when `q` is a projective generator and the actions are right exact.

See more: standard textbooks -/
def pureTensor (ih : ∀ n : N, InternalHom B q n) : M ⥤ N ⥤ (CompositeModel.monad M ih).Algebra :=
  CompositeModel.functor ih

end Published3
