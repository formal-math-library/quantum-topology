/-
Gradings of a linear monoidal category with duals by an abelian group.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.Algebra.Group.Basic

/-!
# Gradings by an abelian group

A grading of a category with tensor products, duals and additive hom-sets by an abelian group
`G` is a family of classes of objects `𝒞 g`, one for each `g : G` (the objects homogeneous of
degree `g`), that is compatible with tensor products and duals and such that objects of
different degrees have no non-zero morphisms between them.  It is the first datum of a relative
modular category.

## Main definitions

* `RelativeModular.IsGrading 𝒞`: the family `𝒞 : G → ObjectProperty C` is a grading.
-/

namespace RelativeModular

open CategoryTheory MonoidalCategory

universe w v u

/-- A family `𝒞 g`, `g : G`, of classes of objects (full subcategories) of `C` is a *grading* of
`C` by the abelian group `G` when

1. the tensor product of an object of `𝒞 g` and an object of `𝒞 h` lies in `𝒞 (g + h)`;
2. the dual of an object of `𝒞 g` lies in `𝒞 (-g)`;
3. every morphism from an object of `𝒞 g` to an object of `𝒞 h` with `g ≠ h` is zero.

Convention: additive notation for `G`; the dual is Mathlib's right dual `Vᘁ` (the source's `V*` with `b_V`, `d_V`).

See more: costantino-geer-patureau-surgery-non-semisimple p.23 -/
structure IsGrading {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [RightRigidCategory C] {G : Type w} [AddCommGroup G] (𝒞 : G → ObjectProperty C) : Prop where
  /-- Degrees add under tensor products. -/
  tensor_mem : ∀ {g h : G} {V W : C}, 𝒞 g V → 𝒞 h W → 𝒞 (g + h) (V ⊗ W)
  /-- The dual of an object of degree `g` has degree `-g`. -/
  rightDual_mem : ∀ {g : G} {V : C}, 𝒞 g V → 𝒞 (-g) Vᘁ
  /-- There is no non-zero morphism between objects of different degrees. -/
  eq_zero_of_ne : ∀ {g h : G} {V W : C}, 𝒞 g V → 𝒞 h W → g ≠ h → ∀ f : V ⟶ W, f = 0

end RelativeModular
