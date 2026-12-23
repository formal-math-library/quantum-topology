/-
Monoidal bimodules over a pair of braided categories, and closed ones.
-/
import Canon.TensorCat.DeligneTensor
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.Functor
import Canon.TensorCat.LinearMonoidalCat
import Canon.TensorCat.ProdBraided
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal bimodules over braided categories

For linear braided monoidal categories `A` and `B`, a monoidal `A`–`B`-bimodule is a linear
monoidal category `P` together with a braided monoidal functor from `Ā × B` to the Drinfeld
centre of `P` that is right exact and linear in each variable, where `Ā` is `A` with the reversed
braiding. For finite categories this is a right exact linear braided monoidal functor on the
Deligne tensor product `Ā ⊠ B`.

* `TensorCat.CentralBimodule k A B`: monoidal `A`–`B`-bimodules.
* `TensorCat.CentralBimodule.IsClosed`: the functor exhibits the centre as the Deligne tensor
  product of `A` and `B`.
* `TensorCat.CentralBimodule.IsEquivalent`: equivalence of monoidal bimodules.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v' u' v₁ u₁ v₂ u₂ v u

set_option linter.checkUnivs false in
/-- A monoidal bimodule over the `k`-linear braided monoidal categories `A` and `B`: a linear
monoidal category `carrier` with a monoidal functor `φ : A × B ⥤ Z(carrier)` to its Drinfeld
centre which is `k`-linear and right exact in each variable (additive and linear on morphisms,
preserving finite colimits) and is braided for the reversed braiding of `A` and the braiding of
`B`.

See more: kong-zheng-center-functor-fully p.18
Convention: any linear monoidal categories, generalising the finite ones (finiteness is assumed where used); the functor is on pairs, right exact and linear in each variable, which for finite categories is the same as a right exact linear functor on `Ā ⊠ B` by its universal property. -/
structure CentralBimodule (k : Type w) [Field k] (A : Type u₁) [Category.{v₁} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [BraidedCategory A] (B : Type u₂) [Category.{v₂} B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] where
  /-- The linear monoidal category. -/
  carrier : LinearMonoidalCat.{w, v', u'} k
  /-- The functor to the centre. -/
  functor : A × B ⥤ DrinfeldCenter carrier
  /-- The monoidal structure of the functor. -/
  [monoidal : functor.Monoidal]
  /-- The functor is right exact in the first variable. -/
  preservesFiniteColimits_left : ∀ b : B,
    Limits.PreservesFiniteColimits (Prod.sectL A b ⋙ functor)
  /-- The functor is right exact in the second variable. -/
  preservesFiniteColimits_right : ∀ a : A,
    Limits.PreservesFiniteColimits (Prod.sectR a B ⋙ functor)
  /-- The functor is additive in the first variable. -/
  additive_left : ∀ b : B, (Prod.sectL A b ⋙ functor).Additive
  /-- The functor is linear in the first variable. -/
  linear_left : ∀ b : B, (Prod.sectL A b ⋙ functor).Linear k
  /-- The functor is additive in the second variable. -/
  additive_right : ∀ a : A, (Prod.sectR a B ⋙ functor).Additive
  /-- The functor is linear in the second variable. -/
  linear_right : ∀ a : A, (Prod.sectR a B ⋙ functor).Linear k
  /-- The functor is braided for the reversed braiding of `A` and the braiding of `B`. -/
  isProdBraided : letI := reverseBraiding A; IsProdBraided functor

namespace CentralBimodule

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] {_ : BraidedCategory A} {B : Type u₂} [Category.{v₂} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] {_ : BraidedCategory B}

instance instMonoidal (P : CentralBimodule.{w, v', u'} k A B) : P.functor.Monoidal :=
  P.monoidal

/-- An equivalence of monoidal bimodules `P` and `Q`: a `k`-linear monoidal equivalence `F` of
the carriers, with a monoidal isomorphism `e` between `F ∘ φ_P` and `φ_Q`, read in the carrier
of `Q`, that carries the images under `F` of the half-braidings of `φ_P (a, b)` to the
half-braidings of `φ_Q (a, b)`. Thus `e` is an isomorphism of monoidal functors between the
composite of `φ_P` with the equivalence of centres induced by `F`, and `φ_Q`.

See more: kong-zheng-center-functor-fully p.19
Convention: the half-braidings are compared at the objects `F U`, which meet every isomorphism class as `F` is an equivalence. -/
def IsEquivalent (P Q : CentralBimodule.{w, v', u'} k A B) : Prop :=
  ∃ (F : P.carrier ⥤ Q.carrier) (_ : F.Monoidal), IsTensorFunctor k F ∧ F.IsEquivalence ∧
    ∃ e : P.functor ⋙ DrinfeldCenter.forget P.carrier ⋙ F ≅
        Q.functor ⋙ DrinfeldCenter.forget Q.carrier,
      NatTrans.IsMonoidal e.hom ∧
      ∀ (x : A × B) (U : P.carrier),
        e.hom.app x ▷ F.obj U ≫ (DrinfeldCenter.halfBraiding (Q.functor.obj x) (F.obj U)).hom =
          μ F ((DrinfeldCenter.forget P.carrier).obj (P.functor.obj x)) U ≫
            F.map (DrinfeldCenter.halfBraiding (P.functor.obj x) U).hom ≫
              δ F U ((DrinfeldCenter.forget P.carrier).obj (P.functor.obj x)) ≫
                F.obj U ◁ e.hom.app x

end CentralBimodule

namespace CentralBimodule

variable {k : Type w} [Field k] {A : Type (max u v)} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] {_ : BraidedCategory A} {B : Type (max u v)} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] {_ : BraidedCategory B}

/-- A monoidal bimodule is closed when its functor `φ` is an equivalence `Ā ⊠ B ≌ Z(P)`: the
centre of the carrier is abelian and `φ` exhibits it as the Deligne tensor product of `A` and
`B`, every functor on `A × B` to a linear abelian category that is right exact and linear in each
variable factoring through `φ` by a right exact linear functor, uniquely up to unique
isomorphism.

See more: kong-zheng-center-functor-fully p.18
See more: kong-zheng-center-functor-fully p.28
Convention: `Ā ⊠ B` is given by its universal property, so that `φ` is an equivalence exactly when it has this property itself. -/
def IsClosed (P : CentralBimodule.{w, v, u} k A B) : Prop :=
  IsDeligneTensorProduct k (Functor.curry.obj P.functor)

end CentralBimodule

end TensorCat
