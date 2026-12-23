/-
The functor from the centre of a monoidal category to the centre of its monoidal opposite.
-/
import Canon.Lemmas.TensorCat.CentreFunctor.ToMop

/-!
# The centre of the monoidal opposite

A half-braiding of an object of a monoidal category `A` is the inverse of a half-braiding of the
same object in the monoidal opposite of `A`.

* `TensorCat.DrinfeldCenter.toMonoidalOpposite A`: the functor from the centre of `A` to the
  centre of the monoidal opposite of `A` that inverts the half-braidings, a monoidal functor
  that is braided from the reversed braiding of the centre of `A`
  (`TensorCat.DrinfeldCenter.μ_toMonoidalOpposite_map_braiding`).
-/

noncomputable section

namespace TensorCat.DrinfeldCenter

open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxMonoidal

universe v u

variable (A : Type u) [Category.{v} A] [MonoidalCategory A]

/-- The functor from the Drinfeld centre of `A` to the Drinfeld centre of the monoidal opposite
of `A` that keeps objects and morphisms and inverts the half-braidings. It is monoidal, the
tensorator at `X`, `Y` being the inverse of the braiding `c_{X,Y}` (in `Aᴹᵒᵖ` the product of
`X` and `Y` is `Y ⊗ X`), and braided from the reversed braiding of `Z(A)` to the braiding of
`Z(Aᴹᵒᵖ)`.

See more: kong-zheng-center-functor-fully p.15 -/
def toMonoidalOpposite : DrinfeldCenter A ⥤ DrinfeldCenter Aᴹᵒᵖ where
  obj X := mk (mop ((forget A).obj X))
    { β := fun U => (halfBraiding X (unmop U)).symm.mop
      monoidal := (mopHalfBraiding X).monoidal
      naturality := (mopHalfBraiding X).naturality }
  map f := (toMop A).map f
  map_id := (toMop A).map_id
  map_comp := (toMop A).map_comp

/-- The monoidal structure of `toMonoidalOpposite`: on underlying objects the tensorator at `X`,
`Y` is the inverse braiding `Y ⊗ X ≅ X ⊗ Y` and the unit constraint is the identity.

See more: kong-zheng-center-functor-fully p.15
Convention: the source's reversed category (reversed product, braiding `c_{a,b}⁻¹`) is read as the same product with braiding `c_{b,a}⁻¹`, identified by the identity with tensorator `c_{a,b}⁻¹`; this tensorator makes the functor braided. -/
instance toMonoidalOppositeMonoidal : (toMonoidalOpposite A).Monoidal :=
  (toMopInvCore A).toMonoidal

/-- `toMonoidalOpposite` carries the reversed braiding to the braiding. -/
theorem μ_toMonoidalOpposite_map_braiding (X Y : DrinfeldCenter A) :
    μ (toMonoidalOpposite A) X Y ≫ (toMonoidalOpposite A).map (β_ Y X).inv =
      (β_ ((toMonoidalOpposite A).obj X) ((toMonoidalOpposite A).obj Y)).hom ≫
        μ (toMonoidalOpposite A) Y X :=
  toMopInvTensorIso_braiding X Y

end TensorCat.DrinfeldCenter

end
