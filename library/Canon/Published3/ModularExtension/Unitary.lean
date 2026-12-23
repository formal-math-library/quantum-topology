/-
Unitary minimal modular extensions with their ribbon structure.
-/
import Canon.ModularExtension.Basic
import Canon.TensorCat.GaussSum

/-!
# Unitary modular extensions

A minimal extension `ι : B ⥤ M` of a braided category by a non-degenerate braided fusion category
`M` need not be unitary.  This file defines when it is, for a dagger and a ribbon structure on `M`.

## Main definition

* `Published3.IsUnitaryExtension ι θ`: the minimal extension `ι : B ⥤ M`, with the ribbon structure
  `θ` of `M`, is unitary.

`TensorCat.ModularExtension B` is the type of the unitary extensions of `B`, without the ribbon
structure, which is determined by the extension.
-/

namespace Published3

open CategoryTheory TensorCat

universe v₁ v₂ u₁ u₂

/-- A minimal extension `ι : B ⥤ M` of the braided category `B`, where `M` has a dagger and the
ribbon structure `θ`, is a **unitary modular extension** when `M` is a unitary braided fusion
category and every simple object of `M` has a positive dimension with respect to `θ`.  Then `M` is a
unitary modular category with its canonical spherical structure.

Convention: the pre-modular structure of the unitary modular category `M` is the argument `θ`, the only one with positive dimensions; `B` may be any braided `ℂ`-linear monoidal category, and `E` in the source is its Müger centre.

See more: lan-kong-wen-modular-extensions p.14
See more: lan-kong-wen-modular-extensions p.15 -/
structure IsUnitaryExtension {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
    [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M] [RightRigidCategory M] [IsFusion ℂ M]
    [DaggerCategory M] (ι : B ⥤ M) [ι.Braided] (θ : 𝟭 M ≅ 𝟭 M) : Prop where
  isMinimalExtension : IsMinimalExtension ι
  isUnitaryBraidedFusion : IsUnitaryBraidedFusion M
  isPositiveTwist : IsPositiveTwist (RingHom.id ℂ) θ

end Published3
