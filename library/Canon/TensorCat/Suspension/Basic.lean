import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat.Linear
import Canon.HigherFusion.BraidedDelooping
import Canon.HigherFusion.DeloopingInclusion
import Canon.Lemmas.Bicategory.PointProjection
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.TensorCat.Picard.InducedBimodule
import Canon.TensorCat.RelativeDeligne

/-!
# The suspension of a braided tensor category

The suspension of a braided tensor category `B` is the idempotent completion of its delooping with
the monoidal structure induced from the braiding. It is the 2-category of finite semisimple left
`B`-module categories with the relative Deligne product over `B`; a left module category is here a
right module category over the monoidal opposite `Bᴹᵒᵖ`.

## Main definitions

* `HigherFusion.DeloopingExtension M`: data exhibiting the monoidal structure `M` on the module
  categories as induced from the monoidal delooping of `B`, along its inclusion.
* `TensorCat.RelativeDeligneTensor M`: data exhibiting the product of `M`, with its associator,
  unit and unitors, as the relative Deligne product over `B`.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod Pseudofunctor.StrongTrans
open Functor.OplaxLeftLinear Functor.OplaxRightLinear Functor.LaxLeftLinear

namespace TensorCat

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]

/-- The arrows of the monoidal opposite are added as arrows of the category. -/
local instance mopPreadditive : Preadditive Bᴹᵒᵖ := Preadditive.monoidalOpposite

/-- The arrows of the monoidal opposite are multiplied by scalars as arrows of the category. -/
local instance mopLinear : Linear k Bᴹᵒᵖ := Linear.monoidalOpposite k

/-- The tensor product of the monoidal opposite is additive. -/
local instance mopMonoidalPreadditive : MonoidalPreadditive Bᴹᵒᵖ :=
  MonoidalPreadditive.monoidalOpposite

/-- The tensor product of the monoidal opposite is linear. -/
local instance mopMonoidalLinear : MonoidalLinear k Bᴹᵒᵖ := MonoidalLinear.monoidalOpposite k

/-- A right module category over `Bᴹᵒᵖ` is a left module category over `B`. -/
local instance mopLeftAction (X : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) :
    MonoidalLeftAction B X.carrier :=
  MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction B X.carrier

section Pure

variable {M N L : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} L]

/-- The value `x ⊠ y` of a balanced functor. -/
abbrev boxObj [Preadditive M] [Linear k M] [MonoidalRightAction B M]
    [Preadditive N] [Linear k N] [MonoidalLeftAction B N] [Preadditive L] [Linear k L]
    (F : BalancedFunctor k B M N L) (x : M) (y : N) : L :=
  (F.functor.obj x).obj y

/-- The value `f ⊠ g` of a functor of two variables. -/
abbrev boxHom (F : M ⥤ N ⥤ L) {x x' : M} {y y' : N} (f : x ⟶ x') (g : y ⟶ y') :
    (F.obj x).obj y ⟶ (F.obj x').obj y' :=
  (F.map f).app y ≫ (F.obj x').map g

/-- The unit object of a monoidal bicategory. -/
abbrev unitObj {C : Type*} [Bicategory C] (M : MonoidalBicategory C) : C := M.tensorUnit.unit

end Pure

section Constraints

/-! The tensor product of `M` is given here by functors `(x, y) ↦ x ⊠ y`, with arrows
`(a ⊙ x) ⊠ y ⟶ a ⊙ (x ⊠ y)`, `(b ⊙ x) ⊠ y ⟶ x ⊠ (b ⊙ y)` and `(F ⊗ G)(x ⊠ y) ⟶ F x ⊠ G y`. -/

variable (M : MonoidalBicategory (SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ))
  (box : ∀ X Y : SemisimpleModuleCat k Bᴹᵒᵖ, X.carrier ⥤ Y.carrier ⥤ (M.tensorObj X Y).carrier)
  (lineator : ∀ {X Y : SemisimpleModuleCat k Bᴹᵒᵖ} (a : B) (x : X.carrier) (y : Y.carrier),
    ((box X Y).obj (a ⊙ₗ x)).obj y ⟶ a ⊙ₗ ((box X Y).obj x).obj y)
  (balancing : ∀ {X Y : SemisimpleModuleCat k Bᴹᵒᵖ} (x : X.carrier) (b : B) (y : Y.carrier),
    ((box X Y).obj (b ⊙ₗ x)).obj y ⟶ ((box X Y).obj x).obj (b ⊙ₗ y))
  (boxMap : ∀ {X X' Y Y' : SemisimpleModuleCat k Bᴹᵒᵖ} (F : X ⟶ X') (G : Y ⟶ Y')
    (x : X.carrier) (y : Y.carrier), (M.tensorHom F G).functor.obj (((box X Y).obj x).obj y) ⟶
      ((box X' Y').obj (F.functor.obj x)).obj (G.functor.obj y))

/-- The associator takes `(x ⊠ y) ⊠ z` to `x ⊠ (y ⊠ z)`, by natural isomorphisms that commute with
the actions of `B` and with the balancings. Through them its naturality cells are those of
`boxMap`. -/
def HasBoxAssoc : Prop :=
  ∃ boxAssoc : ∀ X Y Z : SemisimpleModuleCat k Bᴹᵒᵖ,
    (Functor.postcompose₃.obj (M.assocApp X Y Z).functor).obj
        (bifunctorComp₁₂ (box X Y) (box (M.tensorObj X Y) Z)) ≅
      bifunctorComp₂₃ (box X (M.tensorObj Y Z)) (box Y Z),
  (∀ {X Y Z : SemisimpleModuleCat k Bᴹᵒᵖ} (a : B) (x : X.carrier) (y : Y.carrier) (z : Z.carrier),
    (M.assocApp X Y Z).functor.map (((box (M.tensorObj X Y) Z).map (lineator a x y)).app z ≫
          lineator a (((box X Y).obj x).obj y) z) ≫
        δᵣ (M.assocApp X Y Z).functor _ (mop a) ≫ a ⊴ₗ (((boxAssoc X Y Z).hom.app x).app y).app z =
      (((boxAssoc X Y Z).hom.app (a ⊙ₗ x)).app y).app z ≫
        lineator a x (((box Y Z).obj y).obj z)) ∧
  (∀ {X Y Z : SemisimpleModuleCat k Bᴹᵒᵖ} (x : X.carrier) (b : B) (y : Y.carrier) (z : Z.carrier),
    (M.assocApp X Y Z).functor.map (((box (M.tensorObj X Y) Z).map (balancing x b y)).app z) ≫
        (((boxAssoc X Y Z).hom.app x).app (b ⊙ₗ y)).app z ≫
          ((box X (M.tensorObj Y Z)).obj x).map (lineator b y z) =
      (((boxAssoc X Y Z).hom.app (b ⊙ₗ x)).app y).app z ≫
        balancing x b (((box Y Z).obj y).obj z)) ∧
  (∀ {X Y Z : SemisimpleModuleCat k Bᴹᵒᵖ} (x : X.carrier) (b : B) (y : Y.carrier) (z : Z.carrier),
    (M.assocApp X Y Z).functor.map (((box (M.tensorObj X Y) Z).map (lineator b x y)).app z ≫
          balancing (((box X Y).obj x).obj y) b z) ≫
        (((boxAssoc X Y Z).hom.app x).app y).app (b ⊙ₗ z) =
      (M.assocApp X Y Z).functor.map (((box (M.tensorObj X Y) Z).map (balancing x b y)).app z) ≫
        (((boxAssoc X Y Z).hom.app x).app (b ⊙ₗ y)).app z ≫
          ((box X (M.tensorObj Y Z)).obj x).map (balancing y b z)) ∧
  ∀ {X X' Y Y' Z Z' : SemisimpleModuleCat k Bᴹᵒᵖ} (F : X ⟶ X') (G : Y ⟶ Y') (K : Z ⟶ Z')
      (x : X.carrier) (y : Y.carrier) (z : Z.carrier),
    (M.assocNat F G K).hom.1.app _ ≫
        (M.tensorHom F (M.tensorHom G K)).functor.map
            ((((boxAssoc X Y Z).hom.app x).app y).app z) ≫
          boxMap F (M.tensorHom G K) x (((box Y Z).obj y).obj z) ≫
            ((box X' (M.tensorObj Y' Z')).obj (F.functor.obj x)).map (boxMap G K y z) =
      (M.assocApp X' Y' Z').functor.map
          (boxMap (M.tensorHom F G) K (((box X Y).obj x).obj y) z ≫
            ((box (M.tensorObj X' Y') Z').map (boxMap F G x y)).app (K.functor.obj z)) ≫
        (((boxAssoc X' Y' Z').hom.app (F.functor.obj x)).app (G.functor.obj y)).app
          (K.functor.obj z)

/-- The unit is `B`, and the unitors take `b ⊠ x` and `x ⊠ b` to `b ⊙ x`, by natural isomorphisms
that commute with the actions of `B` and with the balancings, an acting object and `b` being
exchanged by the braiding. Through them their naturality cells are those of `boxMap`. -/
def HasBoxUnit : Prop :=
  ∃ (unit : B ≌ (unitObj M).carrier) (_ : unit.functor.LeftLinear B),
  (∀ {b b' : B} (c : k) (f g : b ⟶ b'),
    unit.functor.map (f + c • g) = unit.functor.map f + c • unit.functor.map g) ∧
  (∃ boxLeft : ∀ X : SemisimpleModuleCat k Bᴹᵒᵖ,
      (Functor.postcompose₂.obj (M.tensorUnit.lApp X).functor).obj
          (unit.functor ⋙ box (unitObj M) X) ≅
        MonoidalLeftAction.curriedAction B X.carrier,
    (∀ {X : SemisimpleModuleCat k Bᴹᵒᵖ} (a b : B) (x : X.carrier),
      (M.tensorUnit.lApp X).functor.map (((box (unitObj M) X).map (δₗ unit.functor a b)).app x ≫
            lineator a (unit.functor.obj b) x) ≫
          δᵣ (M.tensorUnit.lApp X).functor _ (mop a) ≫ a ⊴ₗ ((boxLeft X).hom.app b).app x =
        ((boxLeft X).hom.app (a ⊗ b)).app x ≫ (αₗ a b x).hom) ∧
    (∀ {X : SemisimpleModuleCat k Bᴹᵒᵖ} (b c : B) (x : X.carrier),
      (M.tensorUnit.lApp X).functor.map (((box (unitObj M) X).map (δₗ unit.functor c b)).app x ≫
            balancing (unit.functor.obj b) c x) ≫ ((boxLeft X).hom.app b).app (c ⊙ₗ x) =
        ((boxLeft X).hom.app (c ⊗ b)).app x ≫ (β_ c b).hom ⊵ₗ x ≫ (αₗ b c x).hom) ∧
    ∀ {X Y : SemisimpleModuleCat k Bᴹᵒᵖ} (F : X ⟶ Y) (x : X.carrier),
      (M.tensorUnit.lNat F).hom.1.app _ ≫
          F.functor.map (((boxLeft X).hom.app (𝟙_ B)).app x ≫ (λₗ x).hom) =
        (M.tensorUnit.lApp Y).functor.map
            (boxMap (𝟙 (unitObj M)) F (unit.functor.obj (𝟙_ B)) x) ≫
          ((boxLeft Y).hom.app (𝟙_ B)).app (F.functor.obj x) ≫ (λₗ (F.functor.obj x)).hom) ∧
  ∃ boxRight : ∀ X : SemisimpleModuleCat k Bᴹᵒᵖ,
      (Functor.postcompose₂.obj (M.tensorUnit.rApp X).functor).obj
          (unit.functor ⋙ (box X (unitObj M)).flip) ≅
        MonoidalLeftAction.curriedAction B X.carrier,
    (∀ {X : SemisimpleModuleCat k Bᴹᵒᵖ} (a : B) (x : X.carrier) (b : B),
      (M.tensorUnit.rApp X).functor.map (lineator a x (unit.functor.obj b)) ≫
          δᵣ (M.tensorUnit.rApp X).functor _ (mop a) ≫ a ⊴ₗ ((boxRight X).hom.app b).app x =
        ((boxRight X).hom.app b).app (a ⊙ₗ x) ≫
          (αₗ b a x).inv ≫ (β_ b a).hom ⊵ₗ x ≫ (αₗ a b x).hom) ∧
    (∀ {X : SemisimpleModuleCat k Bᴹᵒᵖ} (x : X.carrier) (b c : B),
      (M.tensorUnit.rApp X).functor.map (balancing x c (unit.functor.obj b) ≫
            ((box X (unitObj M)).obj x).map (μₗ unit.functor c b)) ≫
          ((boxRight X).hom.app (c ⊗ b)).app x =
        ((boxRight X).hom.app b).app (c ⊙ₗ x) ≫ (αₗ b c x).inv ≫ (β_ b c).hom ⊵ₗ x) ∧
    ∀ {X Y : SemisimpleModuleCat k Bᴹᵒᵖ} (F : X ⟶ Y) (x : X.carrier),
      (M.tensorUnit.rNat F).hom.1.app _ ≫
          F.functor.map (((boxRight X).hom.app (𝟙_ B)).app x ≫ (λₗ x).hom) =
        (M.tensorUnit.rApp Y).functor.map
            (boxMap F (𝟙 (unitObj M)) x (unit.functor.obj (𝟙_ B))) ≫
          ((boxRight Y).hom.app (𝟙_ B)).app (F.functor.obj x) ≫ (λₗ (F.functor.obj x)).hom

/-- The associator, the unit and the unitors of `M` are those of the product `⊠`. -/
def HasProductConstraints : Prop :=
  HasBoxAssoc M box lineator balancing boxMap ∧ HasBoxUnit M box lineator balancing boxMap

end Constraints

omit [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] in
/-- The monoidal opposite of a fusion category is multifusion. -/
theorem mopIsMultifusion [IsFusion k B] : IsMultifusion k Bᴹᵒᵖ :=
  have : (unmopFunctor B).Additive := ⟨rfl⟩
  have : (unmopFunctor B).Linear k := ⟨fun _ _ => rfl⟩
  IsMultifusion.mop k

end TensorCat

namespace HigherFusion

attribute [local instance] TensorCat.mopPreadditive TensorCat.mopLinear
  TensorCat.mopMonoidalPreadditive TensorCat.mopMonoidalLinear TensorCat.mopIsMultifusion

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]

/-- For a braided fusion category `B`, data exhibiting a monoidal structure `M` on the 2-category
`Mod(B)` of finite semisimple left `B`-module categories as the one induced from the monoidal
delooping of `B`, which has the structure given by the braiding: a monoidal homomorphism from the
delooping to `M` whose underlying homomorphism is, up to equivalence, the inclusion that sends the
point to `B` as a module over itself. `M` is not required to be linear over `k`, nor to be fusion.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.43, douglas-reutter-fusion-2-categories-4-manifolds p.45
Convention: left modules (right ones by the braiding) are right ones over `Bᴹᵒᵖ`; `Mod(B)` is the completion (DR 1.3.13). Induced: an extension along the inclusion; for `k` algebraically closed of characteristic 0 there is only one, up to equivalence (DR Remark 2.1.22), linear and fusion: none is asked. -/
structure DeloopingExtension [TensorCat.IsFusion k B]
    (M : MonoidalBicategory (SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)) where
  /-- The monoidal homomorphism from the delooping with the structure given by the braiding. -/
  extension : MonoidalHomomorphism (braidedDelooping B) M
  /-- Its underlying homomorphism is the inclusion of the delooping. -/
  extensionIso : Bicategory.Equivalence extension.toPseudofunctor
    (FurtherTheory.onSingleObj (FurtherTheory.deloopingInclusion k Bᴹᵒᵖ))

end HigherFusion

namespace TensorCat

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopLeftAction

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]

/-- A left module category over `B` is a right one, `x ⊙ b` being `b ⊙ x`, through the inverse of the
braiding. -/
local instance mopRightAction (X : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) :
    MonoidalRightAction B X.carrier :=
  @braidedRightAction B _ _ (reverseBraiding B) X.carrier _ _

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- For a braided fusion category `B`, data exhibiting the product of a monoidal structure `M` on
the 2-category `Mod(B)` of finite semisimple left `B`-module categories as the relative Deligne
tensor product over `B`: the tensor product of `M` is `⊠_B` as a homomorphism of its two
arguments. The unit is `B`; the associator takes `(x ⊠ y) ⊠ z` to `x ⊠ (y ⊠ z)` and the unitors
take `b ⊠ x` and `x ⊠ b` to `b ⊙ x`, compatibly with the balancings, with the actions of `B` and
with module functors.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.43
Convention: DR's description of the product as `⊠_B` is read as a property of a structure;
nothing is asked of pentagonator or 2-unitors; unit, associator, unitors and their naturality
cells are those of `⊠_B`. Products by universal property; left modules are right over `Bᴹᵒᵖ`,
and over `B` by the inverse braiding. -/
structure RelativeDeligneTensor [IsFusion k B]
    (M : MonoidalBicategory (SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)) where
  /-- The balanced functor `(x, y) ↦ x ⊠ y` into the tensor product of two objects. -/
  box (X Y : SemisimpleModuleCat k Bᴹᵒᵖ) :
    BalancedFunctor k B X.carrier Y.carrier (M.tensorObj X Y).carrier
  /-- The balanced functor is universal. -/
  isRelativeDeligneProduct (X Y : SemisimpleModuleCat k Bᴹᵒᵖ) :
    IsRelativeDeligneProduct k (box X Y)
  /-- For fixed `y` the functor `x ↦ x ⊠ y` commutes with the actions of `B`. -/
  [boxLinear (X Y : SemisimpleModuleCat k Bᴹᵒᵖ) (y : Y.carrier) :
    ((box X Y).functor.flip.obj y).LeftLinear B]
  /-- The lineators are natural in `y`. -/
  lineator_natural (X Y : SemisimpleModuleCat k Bᴹᵒᵖ) (a : B) (x : X.carrier)
      {y y' : Y.carrier} (g : y ⟶ y') :
    ((box X Y).functor.obj (a ⊙ₗ x)).map g ≫ δₗ ((box X Y).functor.flip.obj y') a x =
      δₗ ((box X Y).functor.flip.obj y) a x ≫ a ⊴ₗ ((box X Y).functor.obj x).map g
  /-- The lineators commute with the balancing up to the middle associator of `X`. -/
  lineator_balancing (X Y : SemisimpleModuleCat k Bᴹᵒᵖ) (a : B) (x : X.carrier) (b : B)
      (y : Y.carrier) :
    letI := @braidedBimoduleCategory B _ _ (reverseBraiding B) X.carrier _ _
    ((box X Y).balancing (a ⊙ₗ x) b y).hom ≫ δₗ ((box X Y).functor.flip.obj (b ⊙ₗ y)) a x =
      ((box X Y).functor.map (BimoduleCategory.middleAssocIso a x b).hom).app y ≫
        δₗ ((box X Y).functor.flip.obj y) a (x ⊙ᵣ b) ≫ a ⊴ₗ ((box X Y).balancing x b y).hom
  /-- The tensor product of two module functors takes `x ⊠ y` to `F x ⊠ G y`. -/
  boxMap {X X' Y Y' : SemisimpleModuleCat k Bᴹᵒᵖ} (F : X ⟶ X') (G : Y ⟶ Y')
      (x : X.carrier) (y : Y.carrier) :
    (M.tensorHom F G).functor.obj (boxObj (box X Y) x y) ≅
      boxObj (box X' Y') (F.functor.obj x) (G.functor.obj y)
  /-- `boxMap` is natural. -/
  boxMap_natural {X X' Y Y' : SemisimpleModuleCat k Bᴹᵒᵖ} (F : X ⟶ X') (G : Y ⟶ Y')
      {x₁ x₂ : X.carrier} {y₁ y₂ : Y.carrier} (f : x₁ ⟶ x₂) (g : y₁ ⟶ y₂) :
    (M.tensorHom F G).functor.map (boxHom (box X Y).functor f g) ≫ (boxMap F G x₂ y₂).hom =
      (boxMap F G x₁ y₁).hom ≫ boxHom (box X' Y').functor (F.functor.map f) (G.functor.map g)
  /-- `boxMap` commutes with the balancings. -/
  boxMap_balancing {X X' Y Y' : SemisimpleModuleCat k Bᴹᵒᵖ} (F : X ⟶ X') (G : Y ⟶ Y')
      (x : X.carrier) (b : B) (y : Y.carrier) :
    (M.tensorHom F G).functor.map ((box X Y).balancing x b y).hom ≫
        (boxMap F G x (b ⊙ₗ y)).hom ≫
        ((box X' Y').functor.obj (F.functor.obj x)).map (δᵣ G.functor y (mop b)) =
      (boxMap F G (b ⊙ₗ x) y).hom ≫
        ((box X' Y').functor.map (δᵣ F.functor x (mop b))).app (G.functor.obj y) ≫
          ((box X' Y').balancing (F.functor.obj x) b (G.functor.obj y)).hom
  /-- `boxMap` commutes with the actions of `B`. -/
  boxMap_lineator {X X' Y Y' : SemisimpleModuleCat k Bᴹᵒᵖ} (F : X ⟶ X') (G : Y ⟶ Y')
      (a : B) (x : X.carrier) (y : Y.carrier) :
    (M.tensorHom F G).functor.map (δₗ ((box X Y).functor.flip.obj y) a x) ≫
        δᵣ (M.tensorHom F G).functor (boxObj (box X Y) x y) (mop a) ≫
        a ⊴ₗ (boxMap F G x y).hom =
      (boxMap F G (a ⊙ₗ x) y).hom ≫
        ((box X' Y').functor.map (δᵣ F.functor x (mop a))).app (G.functor.obj y) ≫
          δₗ ((box X' Y').functor.flip.obj (G.functor.obj y)) a (F.functor.obj x)
  /-- `boxMap` commutes with the module transformations. -/
  boxMap_map₂ {X X' Y Y' : SemisimpleModuleCat k Bᴹᵒᵖ} {F F' : X ⟶ X'} {G G' : Y ⟶ Y'}
      (η : F ⟶ F') (θ : G ⟶ G') (x : X.carrier) (y : Y.carrier) :
    (M.tensorHom₂ η θ).1.app (boxObj (box X Y) x y) ≫ (boxMap F' G' x y).hom =
      (boxMap F G x y).hom ≫ boxHom (box X' Y').functor (η.1.app x) (θ.1.app y)
  /-- `boxMap` commutes with composition. -/
  boxMap_comp {X X' X'' Y Y' Y'' : SemisimpleModuleCat k Bᴹᵒᵖ} (F : X ⟶ X')
      (F' : X' ⟶ X'') (G : Y ⟶ Y') (G' : Y' ⟶ Y'') (x : X.carrier) (y : Y.carrier) :
    (M.tensor.mapComp (F ×ₘ G) (F' ×ₘ G')).hom.1.app (boxObj (box X Y) x y) ≫
        (M.tensorHom F' G').functor.map (boxMap F G x y).hom ≫
          (boxMap F' G' (F.functor.obj x) (G.functor.obj y)).hom =
      (boxMap (F ≫ F') (G ≫ G') x y).hom
  /-- `boxMap` commutes with the identities. -/
  boxMap_id (X Y : SemisimpleModuleCat k Bᴹᵒᵖ) (x : X.carrier) (y : Y.carrier) :
    (M.tensor.mapId (X, Y)).hom.1.app (boxObj (box X Y) x y) =
      (boxMap (𝟙 X) (𝟙 Y) x y).hom
  /-- The associator, the unit and the unitors are those of this product. -/
  [constraints : Fact (HasProductConstraints M (fun X Y => (box X Y).functor)
    (fun {X Y} a x y => δₗ ((box X Y).functor.flip.obj y) a x)
    (fun {X Y} x b y => ((box X Y).balancing x b y).hom) fun F G x y => (boxMap F G x y).hom)]

end TensorCat
