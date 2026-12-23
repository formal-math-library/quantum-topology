/-
Consistent choices of square roots of the dimensions of simple objects.
-/
import Canon.TensorCat.Pivotal
import Mathlib.CategoryTheory.Simple

/-!
# Consistent choices of square roots of dimensions

In a pivotal category over a field `k` in which the endomorphisms of the unit object are the
scalars, every object `X` has a dimension `d_X ∈ k`, `CategoryTheory.PivotalCategoryB.scalarDim`.

* `TensorCat.DimSqrtChoice k C`: a choice of a square root `√d_X ∈ k` for every simple object
  `X`, with `√d_𝟙 = 1` and `√d_{X*} = √d_X` for every dual object `X*` of `X`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- A consistent choice of square roots of dimensions in a pivotal category `C` over `k`: an
element `√d_X` of `k` for each simple object `X` of `C`, whose square is the dimension `d_X` of
`X`, which is `1` for the unit object and is the same for `X` and for every simple object `Y`
that is a dual of `X`.

Convention: `C` is any `k`-linear pivotal category; `d_X` is the `a : k` with `dim X = a • id`, and by default `0` if no such `a` exists or more than one does, which cannot occur in the source, where `End 𝟙 = k`; the unit law is asked if `𝟙` is simple; a dual of `X` is any `Y` with an exact pairing. The source's `C` is a spherical fusion category over an algebraically closed field. A dual need not be the chosen `Xᘁ`, so isomorphic simple objects with a simple dual get equal roots. The pairing has evaluation `Y ⊗ X ⟶ 𝟙` and coevaluation `𝟙 ⟶ X ⊗ Y`, and `dim X` is the left trace of the identity, which in a spherical category is the right trace.

See more: kirillov-balsam-turaev-viro-extended-tqft p.2
See more: kirillov-balsam-turaev-viro-extended-tqft p.2 -/
structure DimSqrtChoice (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] where
  /-- The chosen square root `√d_X` of the dimension of the simple object `X`. -/
  sqrt (X : C) [Simple X] : k
  /-- The square of `√d_X` is the dimension of `X`. -/
  sq_sqrt (X : C) [Simple X] : sqrt X ^ 2 = PivotalCategoryB.scalarDim k X
  /-- The chosen square root of the dimension of the unit object is `1`. -/
  sqrt_unit [Simple (𝟙_ C)] : sqrt (𝟙_ C) = 1
  /-- A simple object `X` and a simple dual `Y` of `X` have the same chosen square root. -/
  sqrt_dual (X Y : C) [Simple X] [Simple Y] [ExactPairing X Y] : sqrt Y = sqrt X

end TensorCat
