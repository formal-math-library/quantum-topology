/-
Tensor categories and braided tensor categories in the presentable setting, as bundled
objects, with their Deligne–Kelly products.
-/
import Canon.Lemmas.PrTensor.Tensor
import Canon.PrTensor.Basic
import Canon.PrTensor.DeligneKelly
import Canon.TensorCat.ProdBraided
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Tensor categories and braided tensor categories as objects

The Morita theories of Brochier, Jordan and Snyder have tensor categories, respectively
braided tensor categories, in the presentable setting as their objects. This file bundles
them, so that one can quantify over them, and describes their monoidal product.

* `PrTensor.TensCat k`: a tensor category in the presentable setting.
* `PrTensor.BrTensCat k`: a braided tensor category in the presentable setting.
* `PrTensor.BrTensCat.bop A`: the same tensor category with the reversed braiding.
* `PrTensor.BrTensCat.vect k`: the category of all vector spaces, the unit object.
* `PrTensor.TensCat.Product C D E`, `PrTensor.BrTensCat.Product A B P`: presentations of a
  (braided) tensor category as the Deligne–Kelly product of two others. No construction of
  the product is chosen.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

universe u

/-- A tensor category in the presentable setting over a field `k`: a locally presentable
`k`-linear category with a monoidal structure whose tensor product is linear and preserves
small colimits in each variable. Nothing is asked of duals or of the unit object.

See more: brochier-jordan-snyder-dualizability p.24 -/
structure TensCat (k : Type u) [Field k] where
  /-- The type of objects. -/
  carrier : Type (u + 1)
  [category : Category.{u} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  [monoidal : MonoidalCategory carrier]
  /-- The monoidal structure is that of a tensor category in the presentable setting. -/
  isPrTensor : IsPrTensor k carrier

namespace TensCat

variable {k : Type u} [Field k]

instance instCategory (C : TensCat k) : Category.{u} C.carrier :=
  C.category

instance instPreadditive (C : TensCat k) : Preadditive C.carrier :=
  C.preadditive

instance instLinear (C : TensCat k) : Linear k C.carrier :=
  C.linear

instance instMonoidalCategory (C : TensCat k) : MonoidalCategory C.carrier :=
  C.monoidal

instance instIsPrTensor (C : TensCat k) : IsPrTensor k C.carrier :=
  C.isPrTensor

end TensCat

/-- A braided tensor category in the presentable setting over a field `k`: a tensor category
in the presentable setting together with a braiding, a natural isomorphism
`x ⊗ y ≅ y ⊗ x` subject to the two hexagon identities.

See more: brochier-jordan-snyder-dualizability p.27 -/
structure BrTensCat (k : Type u) [Field k] where
  /-- The type of objects. -/
  carrier : Type (u + 1)
  [category : Category.{u} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  [monoidal : MonoidalCategory carrier]
  [braided : BraidedCategory carrier]
  /-- The monoidal structure is that of a tensor category in the presentable setting. -/
  isPrTensor : IsPrTensor k carrier

namespace BrTensCat

variable {k : Type u} [Field k]

instance instCategory (A : BrTensCat k) : Category.{u} A.carrier :=
  A.category

instance instPreadditive (A : BrTensCat k) : Preadditive A.carrier :=
  A.preadditive

instance instLinear (A : BrTensCat k) : Linear k A.carrier :=
  A.linear

instance instMonoidalCategory (A : BrTensCat k) : MonoidalCategory A.carrier :=
  A.monoidal

instance instBraidedCategory (A : BrTensCat k) : BraidedCategory A.carrier :=
  A.braided

instance instIsPrTensor (A : BrTensCat k) : IsPrTensor k A.carrier :=
  A.isPrTensor

/-- The tensor category underlying a braided tensor category. -/
def toTensCat (A : BrTensCat k) : TensCat k where
  carrier := A.carrier
  isPrTensor := A.isPrTensor

/-- The braiding reverse of a braided tensor category `A`: the same underlying tensor
category, with the braiding `x ⊗ y ≅ y ⊗ x` replaced by the inverse of the braiding
`y ⊗ x ≅ x ⊗ y` of `A`.

See more: brochier-jordan-snyder-dualizability p.27 -/
@[reducible]
def bop (A : BrTensCat k) : BrTensCat k where
  carrier := A.carrier
  braided := reverseBraiding A.carrier
  isPrTensor := A.isPrTensor

variable (k) in
/-- The braided tensor category of all vector spaces over `k`, with the tensor product
over `k` and the symmetry `v ⊗ w ↦ w ⊗ v`. It is the unit object of the Morita theories.

See more: brochier-jordan-snyder-dualizability p.29 -/
def vect : BrTensCat k where
  carrier := ModuleCat.{u} k
  isPrTensor := isPrTensor_moduleCat k

end BrTensCat

variable {k : Type u} [Field k]

/-- A presentation of the tensor category `E` as a Deligne–Kelly product of the tensor
categories `C` and `D`: a functor `C × D ⥤ E`, `(c, d) ↦ c ⊠ d`, that is universal among
the functors out of `C × D` that are cocontinuous and linear in each variable, together with
a monoidal structure on it for the componentwise tensor product of `C × D`, so that
`(c ⊠ d) ⊗ (c' ⊠ d') ≅ (c ⊗ c') ⊠ (d ⊗ d')` coherently.

See more: brochier-jordan-snyder-dualizability p.37
See more: brochier-jordan-snyder-dualizability p.22 -/
structure TensCat.Product (C D E : TensCat k) where
  /-- The functor `(c, d) ↦ c ⊠ d`. -/
  functor : C.carrier × D.carrier ⥤ E.carrier
  /-- The functor is monoidal for the componentwise tensor product. -/
  [monoidal : functor.Monoidal]
  /-- The functor is a universal cocontinuous bilinear functor. -/
  isDeligneKellyProduct : IsDeligneKellyProduct k (Functor.curry.obj functor)

instance TensCat.Product.instMonoidal {C D E : TensCat k} (T : TensCat.Product C D E) :
    T.functor.Monoidal :=
  T.monoidal

/-- A presentation of the braided tensor category `P` as a Deligne–Kelly product of the
braided tensor categories `A` and `B`, with its componentwise braided tensor structure: a
functor `A × B ⥤ P`, `(a, b) ↦ a ⊠ b`, that is universal among the functors out of
`A × B` that are cocontinuous and linear in each variable, that is monoidal for the
componentwise tensor product, and that carries the pairs of braidings of `A` and of `B` to
the braiding of `P`. This is the monoidal product of objects of the Morita theory of
braided tensor categories.

See more: brochier-jordan-snyder-dualizability p.43
See more: brochier-jordan-snyder-dualizability p.22 -/
structure BrTensCat.Product (A B P : BrTensCat k) where
  /-- The functor `(a, b) ↦ a ⊠ b`. -/
  functor : A.carrier × B.carrier ⥤ P.carrier
  /-- The functor is monoidal for the componentwise tensor product. -/
  [monoidal : functor.Monoidal]
  /-- The functor is braided for the componentwise braiding. -/
  isProdBraided : TensorCat.IsProdBraided functor
  /-- The functor is a universal cocontinuous bilinear functor. -/
  isDeligneKellyProduct : IsDeligneKellyProduct k (Functor.curry.obj functor)

instance BrTensCat.Product.instMonoidal {A B P : BrTensCat k} (T : BrTensCat.Product A B P) :
    T.functor.Monoidal :=
  T.monoidal

end PrTensor
