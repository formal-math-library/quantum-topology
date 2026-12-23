/-
Sub-3-categories of the Morita 3-category of tensor categories, and the sub-3-category of
cp-rigid tensor categories.
-/
import Canon.PrTensor.CompactProjective
import Canon.PrTensor.ExternalProduct
import Canon.PrTensor.InducedFunctor
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The Morita theory `RigidTens`

Brochier, Jordan and Snyder single out, inside the symmetric monoidal Morita 3-category
`Tens` of tensor categories, bimodule categories, bimodule functors and bimodule
transformations, the part on which they prove 2-dualizability.

* `PrTensor.SubTens k`: a symmetric monoidal sub-3-category of `Tens`, given by classes of
  objects, 1-morphisms and 2-morphisms that contain the units and are closed under the
  composites, the Deligne–Kelly products and the equivalences of `Tens`; it is full on
  3-morphisms.
* `PrTensor.SubTens.IsRigidTens S`: the sub-3-category `S` is `RigidTens`. Its objects are the
  cp-rigid tensor categories, its 1-morphisms the bimodule categories with enough compact
  projectives between them, and it is full on 2-morphisms.

That exactly one sub-3-category is `RigidTens` is the definition-proposition of the source,
the theorem `PrTensor.SubTens.IsRigidTens.existsUnique` of `Canon.PrTensor.RigidTens.Sanity`.
-/

namespace PrTensor

open CategoryTheory

universe u

/-- A symmetric monoidal sub-3-category of the Morita 3-category `Tens` of tensor categories
over `k` whose inclusion is full on 3-morphisms, given by its cells: a class of objects (tensor categories), of 1-morphisms
(bimodule categories) and of 2-morphisms (cocontinuous bimodule functors), together with
every 3-morphism (bimodule transformation) between its 2-morphisms, such that
* the sources and the targets of its cells are in it;
* it contains the unit object, the category of vector spaces, and every Deligne–Kelly
  product of two of its objects;
* it contains the identity 1-morphism of each of its objects, every composite of two of
  its 1-morphisms and every Deligne–Kelly product of two of its 1-morphisms;
* it contains the identity functor of each of its 1-morphisms, the composite of any two of
  its 2-morphisms, every functor that two of its 2-morphisms induce between composites of
  1-morphisms, and every Deligne–Kelly product of two of its 2-morphisms;
* it is replete in its 1-morphisms: it contains every equivalence of bimodule categories
  out of one of its 1-morphisms, with its inverse.

Convention: the inclusion is full on 3-morphisms, as for the source's sub-3-category, so closure is asked of objects and of 1- and 2-morphisms; composites and products are taken through presentations; it is replete in 1-morphisms, so it holds the associators, unitors and symmetries between its cells.

See more: brochier-jordan-snyder-dualizability p.47
See more: brochier-jordan-snyder-dualizability p.8 -/
structure SubTens (k : Type u) [Field k] where
  /-- The objects of the sub-3-category. -/
  obj : TensCat k → Prop
  /-- The 1-morphisms of the sub-3-category. -/
  one : ∀ {C D : TensCat k}, BimodCatB C D → Prop
  /-- The 2-morphisms of the sub-3-category. -/
  two : ∀ {C D : TensCat k} {M N : BimodCatB C D}, (M ⟶ N) → Prop
  /-- The source of a 1-morphism is an object. -/
  obj_source {C D : TensCat k} {M : BimodCatB C D} (hM : one M) : obj C
  /-- The target of a 1-morphism is an object. -/
  obj_target {C D : TensCat k} {M : BimodCatB C D} (hM : one M) : obj D
  /-- The source of a 2-morphism is a 1-morphism. -/
  one_source {C D : TensCat k} {M N : BimodCatB C D} {f : M ⟶ N} (hf : two f) : one M
  /-- The target of a 2-morphism is a 1-morphism. -/
  one_target {C D : TensCat k} {M N : BimodCatB C D} {f : M ⟶ N} (hf : two f) : one N
  /-- The category of vector spaces is an object. -/
  obj_vect : obj (BrTensCat.vect k).toTensCat
  /-- A Deligne–Kelly product of two objects is an object. -/
  obj_product {C D E : TensCat k} (T : TensCat.Product C D E) (hC : obj C) (hD : obj D) :
    obj E
  /-- The identity 1-morphism of an object is a 1-morphism. -/
  one_regular {C : TensCat k} (hC : obj C) : one (BimodCatB.regular C)
  /-- A composite of two 1-morphisms is a 1-morphism. -/
  one_composite {B C D : TensCat k} {M : BimodCatB B C} {N : BimodCatB C D}
    {Q : BimodCatB B D} (c : BimodCatB.Composite M N Q) (hM : one M) (hN : one N) : one Q
  /-- A Deligne–Kelly product of two 1-morphisms is a 1-morphism. -/
  one_product {C₁ C₂ C D₁ D₂ D : TensCat k} {M : BimodCatB C₁ D₁} {N : BimodCatB C₂ D₂}
    {TC : TensCat.Product C₁ C₂ C} {TD : TensCat.Product D₁ D₂ D} {Q : BimodCatB C D}
    (P : BimodCatB.ExternalProduct M N TC TD Q) (hM : one M) (hN : one N) : one Q
  /-- The identity functor of a 1-morphism is a 2-morphism. -/
  two_id {C D : TensCat k} {M : BimodCatB C D} (hM : one M) : two (𝟙 M)
  /-- The composite of two 2-morphisms is a 2-morphism. -/
  two_comp {C D : TensCat k} {M N P : BimodCatB C D} {f : M ⟶ N} {g : N ⟶ P} (hf : two f)
    (hg : two g) : two (f ≫ g)
  /-- A functor induced between composites of 1-morphisms by two 2-morphisms is a
  2-morphism. -/
  two_induced {B C D : TensCat k} {M M' : BimodCatB B C} {N N' : BimodCatB C D}
    {Q Q' : BimodCatB B D} (c : BimodCatB.Composite M N Q) (c' : BimodCatB.Composite M' N' Q')
    {f : M ⟶ M'} {g : N ⟶ N'} {h : Q ⟶ Q'} (hh : BimodCatB.IsInducedFunctor c c' f g h)
    (hf : two f) (hg : two g) : two h
  /-- A Deligne–Kelly product of two 2-morphisms is a 2-morphism. -/
  two_product {C₁ C₂ C D₁ D₂ D : TensCat k} {M M' : BimodCatB C₁ D₁} {N N' : BimodCatB C₂ D₂}
    {TC : TensCat.Product C₁ C₂ C} {TD : TensCat.Product D₁ D₂ D} {Q Q' : BimodCatB C D}
    (E : BimodCatB.ExternalProduct M N TC TD Q) (E' : BimodCatB.ExternalProduct M' N' TC TD Q')
    {f : M ⟶ M'} {g : N ⟶ N'} {h : Q ⟶ Q'} (hh : BimodCatB.IsProductFunctor E E' f g h)
    (hf : two f) (hg : two g) : two h
  /-- An equivalence out of a 1-morphism, and its inverse, are 2-morphisms. -/
  two_equivalence {C D : TensCat k} {M N : BimodCatB C D} (e : Bicategory.Equivalence M N)
    (hM : one M) : two e.hom ∧ two e.inv

namespace SubTens

variable {k : Type u} [Field k]

/-- The Morita 3-category `Tens` itself, as the largest of its sub-3-categories: every
tensor category, bimodule category and bimodule functor belongs to it. -/
instance : Top (SubTens k) where
  top := by
    refine' { obj := fun _ => True, one := fun _ => True, two := fun _ => True, .. } <;>
      intros <;> trivial

/-- The objects of `RigidTens`: the cp-rigid tensor categories. -/
def IsRigidTens.IsObj (C : TensCat k) : Prop :=
  IsCpRigid k C.carrier

/-- The 1-morphisms of `RigidTens`: the bimodule categories that have enough compact
projectives. -/
def IsRigidTens.IsOne {C D : TensCat k} (M : BimodCatB C D) : Prop :=
  HasEnoughCompactProjectives k M.carrier

/-- The sub-3-category `S` of `Tens` is the Morita 3-category `RigidTens` of cp-rigid tensor
categories:
* the objects of `S` are exactly the cp-rigid tensor categories;
* its 1-morphisms from one of its objects to another are exactly the bimodule categories
  that have enough compact projectives;
* every cocontinuous bimodule functor between two of its 1-morphisms is one of its
  2-morphisms.

Its 3-morphisms are all the bimodule transformations between its 2-morphisms, and it is
closed under the composition and the Deligne–Kelly product of `Tens`, as every
`PrTensor.SubTens`. The field `k` is arbitrary. The source asserts with the definition that
such a sub-3-category exists; exactly one does.

See more: brochier-jordan-snyder-dualizability p.47
See more: brochier-jordan-snyder-dualizability p.47 -/
def IsRigidTens (S : SubTens k) : Prop :=
  (∀ C : TensCat k, S.obj C ↔ IsRigidTens.IsObj C) ∧
    (∀ {C D : TensCat k} (M : BimodCatB C D), S.obj C → S.obj D →
      (S.one M ↔ IsRigidTens.IsOne M)) ∧
      ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N), S.one M → S.one N → S.two f

end SubTens

end PrTensor
