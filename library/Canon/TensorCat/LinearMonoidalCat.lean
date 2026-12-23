import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Linear monoidal categories, bundled

A linear monoidal category over a field `k` is a linear category with a bilinear monoidal
structure: a monoidal category whose morphism sets are vector spaces over `k`, with composition
and tensor product of morphisms bilinear. No direct sums, kernels or exactness conditions are
part of the notion. Some authors call it a tensor category; others keep that name for
categories with more structure.
`CategoryTheory.LinearMonoidalCat k` is the type of such categories, each given by its type of
objects together with all of its structure. The bundled form is the one in which a
construction that produces a new linear monoidal category from old data, such as the quotient
by a tensor ideal (`Canon.TensorCat.QuotientMonoidal`), is a single definition.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

set_option linter.checkUnivs false in
/-- A linear monoidal category over the field `k`, the tensor category of the source: a linear
category with a bilinear monoidal structure. It is a type of objects with the structure of a
category whose morphism sets are `k`-vector spaces and whose composition is bilinear, and with a
monoidal structure whose tensor product of morphisms is additive and `k`-linear in each
variable.

See more: teleman-five-lectures-tft p.33
Convention: the field is arbitrary, where the source works over the complex numbers. Only a linear category with a bilinear monoidal structure is asked: no direct sums, kernels or exactness conditions, which some authors add. -/
structure LinearMonoidalCat (k : Type w) [Field k] where
  /-- The type of objects. -/
  carrier : Type u
  /-- Morphisms, identities and composition. -/
  [category : Category.{v} carrier]
  /-- Addition of morphisms, for which composition is biadditive. -/
  [preadditive : Preadditive carrier]
  /-- Multiplication of morphisms by scalars, for which composition is bilinear. -/
  [linear : Linear k carrier]
  /-- The tensor product, the unit object, the associator and the unitors. -/
  [monoidalCategory : MonoidalCategory carrier]
  /-- The tensor product of morphisms is additive in each variable. -/
  [monoidalPreadditiveB : MonoidalPreadditive carrier]
  /-- The tensor product of morphisms is `k`-linear in each variable. -/
  [monoidalLinear : MonoidalLinear k carrier]

namespace LinearMonoidalCat

variable {k : Type w} [Field k]

instance instCoeSort : CoeSort (LinearMonoidalCat.{w, v, u} k) (Type u) :=
  ⟨carrier⟩

instance instCategory (A : LinearMonoidalCat.{w, v, u} k) : Category.{v} A :=
  A.category

instance instPreadditive (A : LinearMonoidalCat.{w, v, u} k) : Preadditive A :=
  A.preadditive

instance instLinear (A : LinearMonoidalCat.{w, v, u} k) : Linear k A :=
  A.linear

instance instMonoidalCategory (A : LinearMonoidalCat.{w, v, u} k) : MonoidalCategory A :=
  A.monoidalCategory

instance instMonoidalPreadditive (A : LinearMonoidalCat.{w, v, u} k) : MonoidalPreadditive A :=
  A.monoidalPreadditiveB

instance instMonoidalLinear (A : LinearMonoidalCat.{w, v, u} k) : MonoidalLinear k A :=
  A.monoidalLinear

end LinearMonoidalCat

end CategoryTheory
