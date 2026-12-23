/-
The multiplication functor of a braided linear monoidal category.
-/
import Canon.TensorCat.Deligne
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The multiplication functor `D ⊠ D → D`

For a braided fusion category `D` the tensor product `(X, Y) ↦ X ⊗ Y` extends to a tensor
functor `M : D ⊠ D → D` on the Deligne product, the multiplication functor.  Its tensor
structure is not the obvious one: the isomorphism
`M ((X₁ ⊠ Y₁) ⊗ (X₂ ⊠ Y₂)) ≅ M (X₁ ⊠ Y₁) ⊗ M (X₂ ⊠ Y₂)` moves `X₂` across `Y₁` by the
braiding `c_{X₂,Y₁}` of `D`.

The Deligne product is not constructed in this library: a functor `T : D × D ⥤ P` with
`TensorCat.IsDeligneProduct k T` exhibits `P` as `D ⊠ D`, and the tensor product of `D ⊠ D`
is the bilinear one for which `T` is monoidal, the componentwise tensor product: every object
of `P` is a finite direct sum of objects `X ⊠ Y`, on which a bilinear tensor product is
determined by its values on these objects.  Accordingly no functor is chosen here either:
`TensorCat.IsMultiplicationFunctor k T M` is the property of a linear monoidal functor
`M : P ⥤ D` of being a multiplication functor, and it determines `M` up to isomorphism.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u₁ u₂

variable (k : Type w) [Field k]
  {D : Type u₁} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {P : Type u₂} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]

/-- A `k`-linear monoidal functor `M : P ⥤ D` is a multiplication functor of the braided
tensor category `D`, where the monoidal functor `T : D × D ⥤ P`, written `(X, Y) ↦ X ⊠ Y`,
exhibits the tensor category `P` as the Deligne product `D ⊠ D` with its componentwise tensor
product `(X₁ ⊠ Y₁) ⊗ (X₂ ⊠ Y₂) = (X₁ ⊗ X₂) ⊠ (Y₁ ⊗ Y₂)`: there is an isomorphism
`e_{X,Y} : M (X ⊠ Y) ≅ X ⊗ Y`, natural in `X` and `Y`, under which the tensor structure
`M ((X₁ ⊠ Y₁) ⊗ (X₂ ⊠ Y₂)) ⟶ M (X₁ ⊠ Y₁) ⊗ M (X₂ ⊠ Y₂)` of `M` on these objects is

`id_{X₁} ⊗ c_{X₂,Y₁} ⊗ id_{Y₂} : (X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ⟶ (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂)`,

the exchange of the two middle factors by the braiding `c` of `D` (Mathlib's `tensorμ`).

See more: dgno-braided-fusion-i p.51
See more: dgno-braided-fusion-i p.51
Convention: the source takes `D` braided fusion; here `D` and `P` are any `k`-linear monoidal categories whose tensor products are bilinear on morphisms, `D` braided, with a monoidal Deligne product functor `T`: the tensor product of `P` is then the componentwise one, the only bilinear tensor product on the direct sums of objects `X ⊠ Y` for which `T` is monoidal. The tensor structure is read in the direction `M (A ⊗ B) ⟶ M A ⊗ M B` (Mathlib's `δ`), and no condition on the unit constraint is imposed. -/
structure IsMultiplicationFunctor [BraidedCategory D] [MonoidalPreadditive D]
    [MonoidalLinear k D] [MonoidalPreadditive P] [MonoidalLinear k P] (T : D × D ⥤ P)
    [T.Monoidal] (M : P ⥤ D) [M.Monoidal] [M.Additive] [M.Linear k] : Prop where
  /-- The functor `T` exhibits `P` as the Deligne product of `D` with itself. -/
  isDeligneProduct : IsDeligneProduct k T
  /-- The composite `(X, Y) ↦ M (X ⊠ Y)` is isomorphic to `(X, Y) ↦ X ⊗ Y`, and the
  isomorphism carries the tensor structure of `M` to the exchange of the middle factors by
  the braiding. -/
  exists_iso : ∃ e : T ⋙ M ≅ tensor D, ∀ X₁ Y₁ X₂ Y₂ : D,
    Functor.OplaxMonoidal.δ (T ⋙ M) (X₁, Y₁) (X₂, Y₂) ≫
        (e.hom.app (X₁, Y₁) ⊗ₘ e.hom.app (X₂, Y₂)) =
      e.hom.app (X₁ ⊗ X₂, Y₁ ⊗ Y₂) ≫ tensorμ X₁ X₂ Y₁ Y₂

end TensorCat
