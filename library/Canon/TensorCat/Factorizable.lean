/-
Factorizable braided finite tensor categories.
-/
import Canon.TensorCat.DeligneTensor
import Canon.TensorCat.DrinfeldCenter.Embedding
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Whiskering

/-!
# Factorizability

For a braided linear monoidal category `C` with braiding `c`, the functor of two variables
`(X, Y) ↦ (X ⊗ Y, σ)`, where `σ_W = (c_{X,W} ⊗ Y) ∘ (X ⊗ c_{W,Y}⁻¹)`, goes from `C × C` to the
Drinfeld centre of `C`.  Through it the Deligne tensor product `C ⊠ C^rev` maps to the centre,
and `C` is factorizable when that functor is an equivalence.

## Main definitions

* `TensorCat.factorizationBifunctor C`: the functor of two variables.
* `TensorCat.IsFactorizationFunctor k T G`: `G` is the functor on `C ⊠ C^rev` that it induces.
* `TensorCat.IsFactorizable k C`: that functor is an equivalence.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- The functor of two variables `(X, Y) ↦ (X ⊗ Y, σ)` to the Drinfeld centre, with
`σ_W = (c_{X,W} ⊗ Y) ∘ (X ⊗ c_{W,Y}⁻¹)`: the tensor product in the centre of `X` with the
half-braiding `c_{X,-}` and of `Y` with the half-braiding `c_{-,Y}⁻¹`.

See more: shimizu-non-degeneracy-conditions p.10 -/
def factorizationBifunctor (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] :
    C ⥤ C ⥤ DrinfeldCenter C :=
  DrinfeldCenter.ofBraided C ⋙ curriedTensor (DrinfeldCenter C) ⋙
    (Functor.whiskeringLeft C (DrinfeldCenter C) (DrinfeldCenter C)).obj
      (DrinfeldCenter.ofReverseBraided C)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The functor `G : C ⊠ C^rev ⥤ Z(C)`: `T` exhibits `P` as the Deligne tensor product of `C`
with itself, and `G` is `k`-linear and right exact and sends `X ⊠ Y` to `(X ⊗ Y, σ)`, naturally
in `X` and `Y`.

Convention: `C^rev` has the same underlying linear category as `C`, so `C ⊠ C^rev` is given by a universal right exact bilinear functor from `C × C`; the tensor structure of `G` is not used.

See more: shimizu-non-degeneracy-conditions p.10 -/
structure IsFactorizationFunctor [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
    {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] (T : C ⥤ C ⥤ P)
    (G : P ⥤ DrinfeldCenter C) : Prop where
  /-- `T` is the Deligne tensor product. -/
  isDeligneTensorProduct : IsDeligneTensorProduct k T
  /-- `G` is additive. -/
  additive : G.Additive
  /-- `G` is `k`-linear. -/
  linear : G.Linear k
  /-- `G` is right exact. -/
  preservesFiniteColimits : Limits.PreservesFiniteColimits G
  /-- `G` has the prescribed values on the objects `X ⊠ Y`. -/
  nonempty_iso : Nonempty
    (T ⋙ (Functor.whiskeringRight C P (DrinfeldCenter C)).obj G ≅ factorizationBifunctor C)

/-- A braided finite tensor category `C` is factorizable when the functor
`G : C ⊠ C^rev ⥤ Z(C)` is an equivalence of categories.

Convention: the Deligne tensor product is determined up to equivalence by its universal property, so the condition asks for one presentation of it on which the functor is an equivalence; `C` may be any braided linear monoidal category.

See more: shimizu-non-degeneracy-conditions p.10 -/
def IsFactorizable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] : Prop :=
  ∃ (P : Type u) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P) (T : C ⥤ C ⥤ P)
    (G : P ⥤ DrinfeldCenter C), IsFactorizationFunctor k T G ∧ G.IsEquivalence

end TensorCat
