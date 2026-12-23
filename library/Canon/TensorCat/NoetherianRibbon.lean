/-
Noetherian abelian ribbon categories with finite-dimensional morphism spaces.
-/
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Noetherian abelian ribbon categories

The setting of Lyubashenko's invariants of 3-manifolds and mapping class groups: a ribbon
category that is abelian and noetherian, linear over the field of endomorphisms of its unit
object, in which every scalar is a square, with finite-dimensional morphism spaces and with a
set of isomorphism classes of objects.  The category need not be semisimple.

## Main definitions

* `TensorCat.IsNoetherianAbelianRibbon k θ`: the braided category `C` with duals, linear over
  the field `k`, with the twist `θ`, is such a category.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A braided monoidal `k`-linear category `C` with duals and an automorphism `θ` of its
identity functor is a noetherian abelian ribbon category with finite-dimensional morphism
spaces when

* `θ` is a ribbon structure;
* the additive structure of `C` is that of an abelian category, and the tensor product of
  morphisms is additive and `k`-linear in each variable;
* the map `a ↦ a • 𝟙` from `k` to the endomorphisms of the unit object is a bijection, and
  every element of `k` is a square;
* the space of morphisms between any two objects is finite dimensional over `k`;
* every object is noetherian: its subobjects satisfy the ascending chain condition;
* the isomorphism classes of objects form a set.

Convention: the source's field `End(𝟙)` is `k` with the given linear structure, identified with it by clauses two and three; `θ` is the twist, `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`, the source's `ν`; a set is a type small for the universe of the morphisms.

See more: lyubashenko-invariants-mcg p.6
See more: lyubashenko-invariants-mcg p.7
See more: lyubashenko-invariants-mcg p.6
See more: lyubashenko-invariants-mcg p.7 -/
def IsNoetherianAbelianRibbon (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  IsRibbon θ ∧ (∃ a : Abelian C, a.toPreadditive = ‹Preadditive C›) ∧
    (∃ _ : MonoidalPreadditive C, MonoidalLinear k C) ∧
    Function.Bijective (algebraMap k (End (𝟙_ C))) ∧ (∀ a : k, IsSquare a) ∧
    (∀ X Y : C, Module.Finite k (X ⟶ Y)) ∧ (∀ X : C, IsNoetherianObject X) ∧
    Small.{v} (Skeleton C)

end TensorCat
