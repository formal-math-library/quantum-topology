import Mathlib.CategoryTheory.Products.Basic

/-!
# The twist of a product of two categories with twists

Let `C` and `D` be categories with automorphisms `θ` and `θ'` of their identity functors, as
the twists of two braided, ribbon or pre-modular categories are.  On the Deligne product
`C ⊠ D` the twist is taken one factor at a time: `θ_{X ⊠ Y} = θ_X ⊠ θ_Y`.

A functor `T : C × D ⥤ E` exhibits `E` as the Deligne product `C ⊠ D` when
`TensorCat.IsDeligneProduct k T` holds, and then the object `X ⊠ Y` is `T (X, Y)` and the
morphism `f ⊠ g` is `T (f, g)`.  Accordingly the twist of the product is the property
`TensorCat.IsProdTwist T θ θ' θE` of an automorphism `θE` of the identity functor of `E`: its
component at `T (X, Y)` is `T (θ_X, θ'_Y)`.

The property is stated for every functor `T` of two variables.  For a Deligne product functor
exactly one `θE` has it, and its component at a direct sum of objects `T (X i, Y i)` is the
direct sum of the morphisms `T (θ_{X i}, θ'_{Y i})`, because `θE` is natural.
-/

namespace TensorCat

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- The twist of a product of two categories with twists.  For automorphisms `θ` of the
identity functor of `C` and `θ'` of the identity functor of `D`, an automorphism `θE` of the
identity functor of `E` is the product of `θ` and `θ'` along a functor `T : C × D ⥤ E` of two
variables when its component at each object `T (X, Y)` is the image under `T` of the pair of
the components of `θ` at `X` and of `θ'` at `Y`: `θE_{T (X, Y)} = T (θ_X, θ'_Y)`.

When `T` exhibits `E` as the Deligne product `C ⊠ D`, so that `T (X, Y)` is `X ⊠ Y`, this is
the rule `θ_{X ⊠ Y} = θ_X ⊠ θ_Y` for the twist of the Deligne product of two braided
categories with twists.

Convention: stated for every functor `T` of two variables and for all automorphisms of the identity functors; no condition is put on `θE` at objects other than the `T (X, Y)`, and on a Deligne product, whose objects are direct sums of these, naturality determines `θE`.

See more: standard textbooks -/
def IsProdTwist (T : C × D ⥤ E) (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 D ≅ 𝟭 D) (θE : 𝟭 E ≅ 𝟭 E) : Prop :=
  ∀ (X : C) (Y : D),
    θE.hom.app (T.obj (X, Y)) = T.map (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y))

end TensorCat
