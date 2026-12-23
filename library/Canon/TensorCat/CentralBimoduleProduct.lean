/-
The relative product of two monoidal bimodules over a braided category, by its universal
property.
-/
import Canon.TensorCat.CentralBimoduleAction
import Canon.TensorCat.RelativeDeligne

/-!
# The relative product of monoidal bimodules

Let `P` be a monoidal `A`–`B`-bimodule and `Q` a monoidal `B`–`C`-bimodule. Through their
functors to the centres `B` acts on `P` from the right and on `Q` from the left.

* `TensorCat.CentralBimodule.RelativeProduct P Q R`: a presentation of the monoidal
  `A`–`C`-bimodule `R` as `P ⊠_B Q`: the universal `B`-balanced functor, monoidal for the
  componentwise tensor product and compatible with the functors to the centres.
-/

noncomputable section

namespace TensorCat.CentralBimodule

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [BraidedCategory A] {B : Type u} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B]

attribute [local instance] leftAction rightAction

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

/-- A presentation of the monoidal `A`–`C`-bimodule `R` as the relative product `P ⊠_B Q` of a
monoidal `A`–`B`-bimodule `P` and a monoidal `B`–`C`-bimodule `Q`. The category `B` acts on `P`
from the right by `x ⊗ φ_P (𝟙, b)` and on `Q` from the left by `φ_Q (b, 𝟙) ⊗ y`. The
presentation consists of

* a `B`-balanced functor `(x, y) ↦ x ⊠ y` that exhibits the carrier of `R` as the relative
  Deligne product of the carriers of `P` and `Q` over `B`;
* a monoidal structure on this functor for the componentwise tensor product, compatible with the
  balancing through the half-braidings of `φ_P (𝟙, b)` and `φ_Q (b, 𝟙)`;
* a monoidal isomorphism `φ_P (a, 𝟙) ⊠ φ_Q (𝟙, c) ≅ φ_R (a, c)` under which the half-braiding of
  `φ_R (a, c)` at `x ⊠ y` is the pair of the half-braidings at `x` and at `y`.

The first two are the monoidal category `P ⊠_B Q` of one-sided monoidal modules over `B`; the third
makes it the `A`–`C`-bimodule that is the composite of `P` and `Q` as morphisms from `A` to `B`
and from `B` to `C`, the monoidal bimodule whose closedness and equivalence class are in question.

See more: kong-zheng-center-functor-fully p.24; kong-zheng-center-functor-fully p.28; kong-zheng-center-functor-fully p.19
Convention: `P ⊠_B Q` is given by universal property, its monoidal structure the one making `⊠` monoidal compatibly with the balancing; as bimodules compose (p.24; p.28, `M ⊠_D N` is a `C`–`E`-bimodule), it carries the outer structure `φ_P (a,𝟙) ⊠ φ_Q (𝟙,c)` with componentwise half-braidings. -/
structure RelativeProduct (P : CentralBimodule.{w, v, u} k A B)
    (Q : CentralBimodule.{w, v, u} k B C) (R : CentralBimodule.{w, v, u} k A C) where
  /-- The balanced functor `(x, y) ↦ x ⊠ y`. -/
  balanced : BalancedFunctor k B P.carrier Q.carrier R.carrier
  /-- The balanced functor is universal. -/
  isRelativeDeligneProduct : IsRelativeDeligneProduct k balanced
  /-- The functor `(x, y) ↦ x ⊠ y` is monoidal for the componentwise tensor product. -/
  [monoidal : (Functor.uncurry.obj balanced.functor).Monoidal]
  /-- The balancing in the first factor of a tensor product is compatible with the tensor
  product, through the half-braiding of `φ_P (𝟙, b)`. -/
  balancing_tensor_left (x₁ x₂ : P.carrier) (b : B) (y₁ y₂ : Q.carrier) :
    (balanced.balancing x₁ b y₁).hom ▷ (Functor.uncurry.obj balanced.functor).obj (x₂, y₂) ≫
        μ (Functor.uncurry.obj balanced.functor) (x₁, b ⊙ₗ y₁) (x₂, y₂) =
      μ (Functor.uncurry.obj balanced.functor) (x₁ ⊙ᵣ b, y₁) (x₂, y₂) ≫
        (Functor.uncurry.obj balanced.functor).map
          (Prod.mkHom ((α_ x₁ ((DrinfeldCenter.forget P.carrier).obj (P.right.obj b)) x₂).hom ≫
            x₁ ◁ (DrinfeldCenter.halfBraiding (P.right.obj b) x₂).hom ≫
              (α_ x₁ x₂ ((DrinfeldCenter.forget P.carrier).obj (P.right.obj b))).inv)
            (𝟙 (y₁ ⊗ y₂))) ≫
          (balanced.balancing (x₁ ⊗ x₂) b (y₁ ⊗ y₂)).hom ≫
            (Functor.uncurry.obj balanced.functor).map
              (Prod.mkHom (𝟙 (x₁ ⊗ x₂))
                (α_ ((DrinfeldCenter.forget Q.carrier).obj (Q.left.obj b)) y₁ y₂).inv)
  /-- The balancing in the second factor of a tensor product is compatible with the tensor
  product, through the half-braiding of `φ_Q (b, 𝟙)`. -/
  balancing_tensor_right (x₁ x₂ : P.carrier) (b : B) (y₁ y₂ : Q.carrier) :
    (Functor.uncurry.obj balanced.functor).obj (x₁, y₁) ◁ (balanced.balancing x₂ b y₂).hom ≫
        μ (Functor.uncurry.obj balanced.functor) (x₁, y₁) (x₂, b ⊙ₗ y₂) =
      μ (Functor.uncurry.obj balanced.functor) (x₁, y₁) (x₂ ⊙ᵣ b, y₂) ≫
        (Functor.uncurry.obj balanced.functor).map
          (Prod.mkHom (α_ x₁ x₂ ((DrinfeldCenter.forget P.carrier).obj (P.right.obj b))).inv
            (𝟙 (y₁ ⊗ y₂))) ≫
          (balanced.balancing (x₁ ⊗ x₂) b (y₁ ⊗ y₂)).hom ≫
            (Functor.uncurry.obj balanced.functor).map
              (Prod.mkHom (𝟙 (x₁ ⊗ x₂))
                ((α_ ((DrinfeldCenter.forget Q.carrier).obj (Q.left.obj b)) y₁ y₂).inv ≫
                  (DrinfeldCenter.halfBraiding (Q.left.obj b) y₁).hom ▷ y₂ ≫
                    (α_ y₁ ((DrinfeldCenter.forget Q.carrier).obj (Q.left.obj b)) y₂).hom))
  /-- The isomorphism `φ_P (a, 𝟙) ⊠ φ_Q (𝟙, c) ≅ φ_R (a, c)`. -/
  centralIso :
    (P.left ⋙ DrinfeldCenter.forget P.carrier).prod
        (Q.right ⋙ DrinfeldCenter.forget Q.carrier) ⋙ Functor.uncurry.obj balanced.functor ≅
      R.functor ⋙ DrinfeldCenter.forget R.carrier
  /-- The isomorphism is monoidal. -/
  centralIso_isMonoidal : NatTrans.IsMonoidal centralIso.hom
  /-- The half-braiding of `φ_R (a, c)` at `x ⊠ y` is the pair of half-braidings. -/
  centralIso_halfBraiding (p : A × C) (x : P.carrier) (y : Q.carrier) :
    centralIso.hom.app p ▷ (Functor.uncurry.obj balanced.functor).obj (x, y) ≫
        (DrinfeldCenter.halfBraiding (R.functor.obj p)
          ((Functor.uncurry.obj balanced.functor).obj (x, y))).hom =
      μ (Functor.uncurry.obj balanced.functor)
          ((DrinfeldCenter.forget P.carrier).obj (P.left.obj p.1),
            (DrinfeldCenter.forget Q.carrier).obj (Q.right.obj p.2)) (x, y) ≫
        (Functor.uncurry.obj balanced.functor).map
          (Prod.mkHom (DrinfeldCenter.halfBraiding (P.left.obj p.1) x).hom
            (DrinfeldCenter.halfBraiding (Q.right.obj p.2) y).hom) ≫
          δ (Functor.uncurry.obj balanced.functor) (x, y)
            ((DrinfeldCenter.forget P.carrier).obj (P.left.obj p.1),
              (DrinfeldCenter.forget Q.carrier).obj (Q.right.obj p.2)) ≫
            (Functor.uncurry.obj balanced.functor).obj (x, y) ◁ centralIso.hom.app p

end TensorCat.CentralBimodule
