/-
The families of vector spaces indexed by the labels of a system of 6j-symbols.
-/
import Canon.Published3.TensorCat.SixjSymbols
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# The objects of the tensor category of a system of 6j-symbols

The tensor category of a system of 6j-symbols has as its objects the families of
finite-dimensional vector spaces indexed by the labels, and as its morphisms the families of linear
maps. The fusion rules define their product, in `Canon.Published3.TensorCat.SixjProduct`.

## Main definitions

* `Published3.SixjSymbols.Cat`: the objects of the tensor category.
-/

open CategoryTheory

universe u w

namespace Published3.SixjSymbols

variable {k : Type u} [Field k] {M : Type w} [Fintype M] [DecidableEq M]

/-- The objects of the tensor category of a system `D` of 6j-symbols: the families `A = (A_a)` of
finite-dimensional vector spaces over `k` indexed by the labels. They do not depend on the
6j-symbols, which enter through the tensor product.

See more: kitaev-anyons p.96 ; kitaev-anyons p.99
Convention: the set of labels is finite, so there is no condition that almost all of the spaces are zero; the spaces are over any field and have no inner product. -/
structure Cat (D : SixjSymbols k M) where
  /-- The vector space at a label. -/
  space : M → Type (max u w)
  [addCommGroup : ∀ a, AddCommGroup (space a)]
  [module : ∀ a, Module k (space a)]
  [finite : ∀ a, Module.Finite k (space a)]

variable {D : SixjSymbols k M}

instance instAddCommGroupSpace (A : D.Cat) (a : M) : AddCommGroup (A.space a) :=
  A.addCommGroup a

instance instModuleSpace (A : D.Cat) (a : M) : Module k (A.space a) :=
  A.module a

/-- A morphism from `A` to `B` is a family of linear maps `A_a → B_a`. They are composed label by
label. -/
instance category : Category D.Cat where
  Hom A B := ∀ a, A.space a →ₗ[k] B.space a
  id _ _ := LinearMap.id
  comp f g a := g a ∘ₗ f a

end Published3.SixjSymbols
