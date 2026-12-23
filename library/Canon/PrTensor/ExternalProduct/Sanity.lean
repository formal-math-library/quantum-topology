/-
Tests for the product of bimodule categories in the presentable setting and for the products
of their functors and transformations.
-/
import Canon.Lemmas.PrTensor.ActionGenerators
import Canon.Lemmas.PrTensor.DeligneKellyBifunctors
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.LineatorGenerators
import Canon.Lemmas.PrTensor.ProductFunctorExistence
import Canon.Lemmas.PrTensor.VectProduct
import Canon.Lemmas.TensorCat.CurriedBraided
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.Shimizu.CentralLifts
import Canon.PrTensor.Bimodule.Sanity
import Canon.PrTensor.Cells.Sanity
import Canon.PrTensor.ExternalProduct
import Canon.TensorCat.TC.Product

/-!
# Tests for products of bimodule categories, bimodule functors and transformations

Products of 1-morphisms (`PrTensor.BimodCatB.ExternalProduct`):

* For a presentation `TA` of `A` as `A₁ ⊠ A₂`, the functor of `TA` presents the identity
  bimodule category of `A` as the product of those of `A₁` and `A₂`
  (`BimodCatB.ExternalProduct.ofProduct`): the laws of an external product are then the laws of
  a monoidal functor.
* Every functor that is cocontinuous and linear in each variable factors through an external
  product, and two external products of the same bimodule categories differ by an
  equivalence.
* An external product can be carried along an isomorphism of functors of two variables
  (`BimodCatB.ExternalProduct.ofIso`); every law of an external product enters.
* The unit laws determine the comparison isomorphisms at the unit objects: they are
  composites of unitors, the same for all external products with isomorphic functors, and
  cannot be rescaled.
* The bimodule structure of an external product is determined by those of the factors. Each
  action, as a functor of two variables, is the only functor cocontinuous and linear in each
  variable with the values `(a₁ ⊙ₗ m) ⊠ (a₂ ⊙ₗ n)`, or `(m ⊙ᵣ b₁) ⊠ (n ⊙ᵣ b₂)`, at the
  objects `a₁ ⊠ a₂`, or `b₁ ⊠ b₂`, and `m ⊠ n`: here the naturality of the comparison
  isomorphisms enters. The associators of the two actions and the middle associator are the
  only natural families of morphisms that the comparison isomorphisms carry to those of the
  factors: here the associativity laws and the middle law enter.
* In an external product of identity bimodule categories every value is the action of a
  product object on the value at the unit objects; for the category of vector spaces the
  value at the ground fields is not zero, so that the zero functor presents no external
  product.
* The Deligne tensor product of finite bimodule categories
  (`TensorCat.FinBimodCat.ExternalProduct`) maps to the external product in the presentable
  setting, `m ⊠ n` going to `m ⊠ n`.

Products of 2-morphisms and of 3-morphisms (`PrTensor.BimodCatB.IsProductFunctor`,
`PrTensor.BimodCatB.IsProductTransformation`):

* Every two bimodule functors `F` and `G` have a product, between any external products of their
  sources and of their targets.
* Identities have the identity as a product, and products compose: if `H` is a product of
  `F` and `G` and `H'` is a product of `F'` and `G'`, then `H ≫ H'` is a product of `F ≫ F'`
  and `G ≫ G'`; a product of two 2-morphisms is unique up to isomorphism of 2-morphisms, and
  every 2-morphism isomorphic to a product is a product.
  Isomorphisms that are not natural present no product (`PrTensor.BimodCatB.IsProductVia`):
  on vector spaces, minus the identity of `m ⊗ n` when `m` is one-dimensional and the
  identity otherwise.
* Tensoring on the right in braided tensor categories, whose left lineators are associators
  and whose right lineators are braidings: for a product `A` of the braided tensor categories
  `A₁` and `A₂`, tensoring with `v ⊠ w` is a product of tensoring with `v` and tensoring with
  `w`, because the presentation is monoidal and carries the braidings to the braiding; and
  tensoring with `x` is such a product exactly when `x ≅ v ⊠ w`, so that tensoring with the
  plane is not a product of tensoring with the line and tensoring with the line.
* A product of 3-morphisms is taken through comparison isomorphisms that present its source
  and its target as products of the sources and of the targets. Through given comparison
  isomorphisms every two 3-morphisms have exactly one product; products preserve identities
  and invertibility, and they compose. The 3-morphism of `f ⊠ g` is the product of the
  3-morphisms of `f` and of `g` through the tensorators; through the identity isomorphisms
  the product of the scalars `a` and `b` is the scalar `a * b` and no other scalar, and the
  scalar `0` is not a product of identities through any comparison isomorphisms. Isomorphisms
  that are not natural are no comparison isomorphisms, even for the zero 3-morphisms. Changing
  the comparison isomorphisms composes the product with invertible 3-morphisms of the source
  and of the target, and all products of the same pair arise in this way.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

open TensorCat (curry_δ_naturality_left curry_δ_naturality_right curry_δ_associativity
  curry_δ_associativity_inv curry_δ_left_unitality curry_δ_right_unitality
  BimoduleCategory.middleAssocIso BimoduleCategory.middleAssocIso_hom_naturality)

universe u

namespace BimodCatB

variable {k : Type u} [Field k] {A₁ A₂ A : TensCat k}

/-- An example: the functor of a presentation `TA` of `A` as `A₁ ⊠ A₂` presents the identity
bimodule category of `A` as the product of the identity bimodule categories of `A₁` and `A₂`.
The comparison isomorphisms are the inverses of the tensorator of `TA`, and the laws of an
external product are the laws of a monoidal functor. -/
def ExternalProduct.ofProduct (TA : TensCat.Product A₁ A₂ A) :
    ExternalProduct (BimodCatB.regular A₁) (BimodCatB.regular A₂) TA TA
      (BimodCatB.regular A) where
  functor := Functor.curry.obj TA.functor
  isDeligneKellyProduct := TA.isDeligneKellyProduct
  leftIso a₁ a₂ m n := (Functor.Monoidal.μIso TA.functor (a₁, a₂) (m, n)).symm
  rightIso m n b₁ b₂ := (Functor.Monoidal.μIso TA.functor (m, n) (b₁, b₂)).symm
  leftIso_naturality f₁ f₂ g h := curry_δ_naturality_left TA.functor f₁ f₂ g h
  rightIso_naturality g h f₁ f₂ := curry_δ_naturality_right TA.functor g h f₁ f₂
  leftIso_associativity a₁ a₁' a₂ a₂' m n := curry_δ_associativity TA.functor a₁ a₁' m a₂ a₂' n
  leftIso_unitality m n := curry_δ_left_unitality TA.functor m n
  rightIso_associativity m n b₁ b₁' b₂ b₂' :=
    curry_δ_associativity_inv TA.functor m b₁ b₁' n b₂ b₂'
  rightIso_unitality m n := curry_δ_right_unitality TA.functor m n
  middle a₁ a₂ m n b₁ b₂ := curry_δ_associativity TA.functor a₁ m b₁ a₂ n b₂

/-- The universal property of an external product of bimodule categories: every functor
out of `M × N` that is cocontinuous and linear in each variable, with values in a locally
presentable linear category, is isomorphic to the composite of the presentation with a
cocontinuous linear functor. -/
theorem ExternalProduct.exists_factorization {B₁ B₂ B : TensCat k}
    {M : BimodCatB A₁ B₁} {N : BimodCatB A₂ B₂} {TA : TensCat.Product A₁ A₂ A}
    {TB : TensCat.Product B₁ B₂ B} {P : BimodCatB A B}
    (E : ExternalProduct M N TA TB P) (L : Type (u + 1)) [Category.{u} L] [Preadditive L]
    [Linear k L] [IsLocallyPresentable.{u} L] (F : M.carrier ⥤ N.carrier ⥤ L)
    (hF : IsCocontinuousBilinear k F) :
    ∃ G : P.carrier ⥤ L, IsCocontinuousLinear k G ∧
      Nonempty (E.functor ⋙ (Functor.whiskeringRight _ _ _).obj G ≅ F) :=
  E.isDeligneKellyProduct.exists_comp_iso k F hF

section Laws

variable {B₁ B₂ B : TensCat k} {M : BimodCatB A₁ B₁}
  {N : BimodCatB A₂ B₂} {TA : TensCat.Product A₁ A₂ A}
  {TB : TensCat.Product B₁ B₂ B} {P : BimodCatB A B}

/-- An external product carried along an isomorphism of functors of two variables: the
functor `F` isomorphic to the presenting functor presents the same product, with the
comparison isomorphisms conjugated by the isomorphism. -/
def ExternalProduct.ofIso (E : ExternalProduct M N TA TB P)
    {F : M.carrier ⥤ N.carrier ⥤ P.carrier} (e : E.functor ≅ F) :
    ExternalProduct M N TA TB P where
  functor := F
  isDeligneKellyProduct := E.isDeligneKellyProduct.of_iso e
  leftIso a₁ a₂ m n :=
    { hom := (e.inv.app (a₁ ⊙ₗ m)).app (a₂ ⊙ₗ n) ≫ (E.leftIso a₁ a₂ m n).hom ≫
        TA.functor.obj (a₁, a₂) ⊴ₗ (e.hom.app m).app n
      inv := TA.functor.obj (a₁, a₂) ⊴ₗ (e.inv.app m).app n ≫ (E.leftIso a₁ a₂ m n).inv ≫
        (e.hom.app (a₁ ⊙ₗ m)).app (a₂ ⊙ₗ n)
      hom_inv_id := by
        simp [← MonoidalLeftAction.actionHomRight_comp_assoc]
      inv_hom_id := by
        simp [← MonoidalLeftAction.actionHomRight_comp] }
  rightIso m n b₁ b₂ :=
    { hom := (e.inv.app (m ⊙ᵣ b₁)).app (n ⊙ᵣ b₂) ≫ (E.rightIso m n b₁ b₂).hom ≫
        (e.hom.app m).app n ⊵ᵣ TB.functor.obj (b₁, b₂)
      inv := (e.inv.app m).app n ⊵ᵣ TB.functor.obj (b₁, b₂) ≫ (E.rightIso m n b₁ b₂).inv ≫
        (e.hom.app (m ⊙ᵣ b₁)).app (n ⊙ᵣ b₂)
      hom_inv_id := by
        simp [← MonoidalRightAction.comp_actionHomLeft_assoc]
      inv_hom_id := by
        simp [← MonoidalRightAction.comp_actionHomLeft] }
  leftIso_naturality {a₁ a₁' a₂ a₂' m m' n n'} f₁ f₂ g h := by
    have h1 := E.leftIso_naturality f₁ f₂ g h
    have h2 : (F.map (f₁ ⊙ₗₘ g)).app (a₂ ⊙ₗ n) ≫ (F.obj (a₁' ⊙ₗ m')).map (f₂ ⊙ₗₘ h) ≫
        (e.inv.app (a₁' ⊙ₗ m')).app (a₂' ⊙ₗ n') =
        (e.inv.app (a₁ ⊙ₗ m)).app (a₂ ⊙ₗ n) ≫ (E.functor.map (f₁ ⊙ₗₘ g)).app (a₂ ⊙ₗ n) ≫
          (E.functor.obj (a₁' ⊙ₗ m')).map (f₂ ⊙ₗₘ h) := by
      rw [(e.inv.app (a₁' ⊙ₗ m')).naturality, ← Category.assoc, NatTrans.naturality_app,
        Category.assoc]
    have h3 : ((E.functor.map g).app n ≫ (E.functor.obj m').map h) ≫ (e.hom.app m').app n' =
        (e.hom.app m).app n ≫ (F.map g).app n ≫ (F.obj m').map h := by
      rw [Category.assoc, (e.hom.app m').naturality, ← Category.assoc, NatTrans.naturality_app,
        Category.assoc]
    dsimp only
    rw [reassoc_of% h2, reassoc_of% h1, Category.assoc, Category.assoc]
    congr 2
    rw [← MonoidalLeftAction.id_actionHom, ← MonoidalLeftAction.id_actionHom,
      ← MonoidalLeftAction.actionHom_comp, ← MonoidalLeftAction.actionHom_comp, h3,
      Category.id_comp, Category.comp_id]
  rightIso_naturality {m m' n n' b₁ b₁' b₂ b₂'} g h f₁ f₂ := by
    have h1 := E.rightIso_naturality g h f₁ f₂
    have h2 : (F.map (g ⊙ᵣₘ f₁)).app (n ⊙ᵣ b₂) ≫ (F.obj (m' ⊙ᵣ b₁')).map (h ⊙ᵣₘ f₂) ≫
        (e.inv.app (m' ⊙ᵣ b₁')).app (n' ⊙ᵣ b₂') =
        (e.inv.app (m ⊙ᵣ b₁)).app (n ⊙ᵣ b₂) ≫ (E.functor.map (g ⊙ᵣₘ f₁)).app (n ⊙ᵣ b₂) ≫
          (E.functor.obj (m' ⊙ᵣ b₁')).map (h ⊙ᵣₘ f₂) := by
      rw [(e.inv.app (m' ⊙ᵣ b₁')).naturality, ← Category.assoc, NatTrans.naturality_app,
        Category.assoc]
    have h3 : ((E.functor.map g).app n ≫ (E.functor.obj m').map h) ≫ (e.hom.app m').app n' =
        (e.hom.app m).app n ≫ (F.map g).app n ≫ (F.obj m').map h := by
      rw [Category.assoc, (e.hom.app m').naturality, ← Category.assoc, NatTrans.naturality_app,
        Category.assoc]
    dsimp only
    rw [reassoc_of% h2, reassoc_of% h1, Category.assoc, Category.assoc]
    congr 2
    rw [← MonoidalRightAction.actionHom_id, ← MonoidalRightAction.actionHom_id,
      ← MonoidalRightAction.actionHom_comp, ← MonoidalRightAction.actionHom_comp, h3,
      Category.id_comp, Category.comp_id]
  leftIso_associativity a₁ a₁' a₂ a₂' m n := by
    have h1 := E.leftIso_associativity a₁ a₁' a₂ a₂' m n
    have h2 : (F.map (αₗ a₁ a₁' m).hom).app ((a₂ ⊗ a₂') ⊙ₗ n) ≫
        (F.obj (a₁ ⊙ₗ a₁' ⊙ₗ m)).map (αₗ a₂ a₂' n).hom ≫
        (e.inv.app (a₁ ⊙ₗ a₁' ⊙ₗ m)).app (a₂ ⊙ₗ a₂' ⊙ₗ n) =
        (e.inv.app ((a₁ ⊗ a₁') ⊙ₗ m)).app ((a₂ ⊗ a₂') ⊙ₗ n) ≫
          (E.functor.map (αₗ a₁ a₁' m).hom).app ((a₂ ⊗ a₂') ⊙ₗ n) ≫
          (E.functor.obj (a₁ ⊙ₗ a₁' ⊙ₗ m)).map (αₗ a₂ a₂' n).hom := by
      rw [(e.inv.app (a₁ ⊙ₗ a₁' ⊙ₗ m)).naturality, ← Category.assoc, NatTrans.naturality_app,
        Category.assoc]
    have h3 : TA.functor.obj (a₁, a₂) ⊴ₗ (e.hom.app (a₁' ⊙ₗ m)).app (a₂' ⊙ₗ n) ≫
        TA.functor.obj (a₁, a₂) ⊴ₗ ((e.inv.app (a₁' ⊙ₗ m)).app (a₂' ⊙ₗ n) ≫
          (E.leftIso a₁' a₂' m n).hom ≫ TA.functor.obj (a₁', a₂') ⊴ₗ (e.hom.app m).app n) =
        TA.functor.obj (a₁, a₂) ⊴ₗ (E.leftIso a₁' a₂' m n).hom ≫
          TA.functor.obj (a₁, a₂) ⊴ₗ TA.functor.obj (a₁', a₂') ⊴ₗ (e.hom.app m).app n := by
      simp [← MonoidalLeftAction.actionHomRight_comp]
    have h4 : δ TA.functor (a₁, a₂) (a₁', a₂') ⊵ₗ (E.functor.obj m).obj n ≫
        (αₗ (TA.functor.obj (a₁, a₂)) (TA.functor.obj (a₁', a₂')) ((E.functor.obj m).obj n)).hom ≫
        TA.functor.obj (a₁, a₂) ⊴ₗ TA.functor.obj (a₁', a₂') ⊴ₗ (e.hom.app m).app n =
        TA.functor.obj ((a₁, a₂) ⊗ (a₁', a₂')) ⊴ₗ (e.hom.app m).app n ≫
          δ TA.functor (a₁, a₂) (a₁', a₂') ⊵ₗ (F.obj m).obj n ≫
          (αₗ (TA.functor.obj (a₁, a₂)) (TA.functor.obj (a₁', a₂')) ((F.obj m).obj n)).hom := by
      rw [MonoidalLeftAction.action_exchange_assoc, MonoidalLeftAction.tensor_actionHomRight]
      simp
    dsimp only
    simp only [Category.assoc]
    rw [reassoc_of% h2, h3, reassoc_of% h1, h4]
    rfl
  leftIso_unitality m n := by
    have h1 := E.leftIso_unitality m n
    dsimp only
    simp only [Category.assoc]
    rw [MonoidalLeftAction.action_exchange_assoc,
      ← MonoidalLeftAction.actionUnitIso_hom_naturality, reassoc_of% h1]
    simp
  rightIso_associativity m n b₁ b₁' b₂ b₂' := by
    have h1 := E.rightIso_associativity m n b₁ b₁' b₂ b₂'
    have h2 : (F.map (αᵣ m b₁ b₁').hom).app (n ⊙ᵣ (b₂ ⊗ b₂')) ≫
        (F.obj ((m ⊙ᵣ b₁) ⊙ᵣ b₁')).map (αᵣ n b₂ b₂').hom ≫
        (e.inv.app ((m ⊙ᵣ b₁) ⊙ᵣ b₁')).app ((n ⊙ᵣ b₂) ⊙ᵣ b₂') =
        (e.inv.app (m ⊙ᵣ (b₁ ⊗ b₁'))).app (n ⊙ᵣ (b₂ ⊗ b₂')) ≫
          (E.functor.map (αᵣ m b₁ b₁').hom).app (n ⊙ᵣ (b₂ ⊗ b₂')) ≫
          (E.functor.obj ((m ⊙ᵣ b₁) ⊙ᵣ b₁')).map (αᵣ n b₂ b₂').hom := by
      rw [(e.inv.app ((m ⊙ᵣ b₁) ⊙ᵣ b₁')).naturality, ← Category.assoc,
        NatTrans.naturality_app, Category.assoc]
    have h3 : (e.hom.app (m ⊙ᵣ b₁)).app (n ⊙ᵣ b₂) ⊵ᵣ TB.functor.obj (b₁', b₂') ≫
        ((e.inv.app (m ⊙ᵣ b₁)).app (n ⊙ᵣ b₂) ≫ (E.rightIso m n b₁ b₂).hom ≫
          (e.hom.app m).app n ⊵ᵣ TB.functor.obj (b₁, b₂)) ⊵ᵣ TB.functor.obj (b₁', b₂') =
        (E.rightIso m n b₁ b₂).hom ⊵ᵣ TB.functor.obj (b₁', b₂') ≫
          ((e.hom.app m).app n ⊵ᵣ TB.functor.obj (b₁, b₂)) ⊵ᵣ TB.functor.obj (b₁', b₂') := by
      simp [← MonoidalRightAction.comp_actionHomLeft]
    have h4 : (E.functor.obj m).obj n ⊴ᵣ δ TB.functor (b₁, b₂) (b₁', b₂') ≫
        (αᵣ ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂)) (TB.functor.obj (b₁', b₂'))).hom ≫
        ((e.hom.app m).app n ⊵ᵣ TB.functor.obj (b₁, b₂)) ⊵ᵣ TB.functor.obj (b₁', b₂') =
        (e.hom.app m).app n ⊵ᵣ TB.functor.obj ((b₁, b₂) ⊗ (b₁', b₂')) ≫
          (F.obj m).obj n ⊴ᵣ δ TB.functor (b₁, b₂) (b₁', b₂') ≫
          (αᵣ ((F.obj m).obj n) (TB.functor.obj (b₁, b₂)) (TB.functor.obj (b₁', b₂'))).hom := by
      rw [← MonoidalRightAction.action_exchange_assoc, MonoidalRightAction.actionHomLeft_tensor]
      simp
    dsimp only
    simp only [Category.assoc]
    rw [reassoc_of% h2, h3, reassoc_of% h1, h4]
    rfl
  rightIso_unitality m n := by
    have h1 := E.rightIso_unitality m n
    dsimp only
    simp only [Category.assoc]
    rw [← MonoidalRightAction.action_exchange_assoc,
      ← MonoidalRightAction.actionUnitIso_hom_naturality, reassoc_of% h1]
    simp
  middle a₁ a₂ m n b₁ b₂ := by
    have h1 := E.middle a₁ a₂ m n b₁ b₂
    have h2 : (F.map (BimoduleCategory.middleAssocIso a₁ m b₁).hom).app ((a₂ ⊙ₗ n) ⊙ᵣ b₂) ≫
        (F.obj (a₁ ⊙ₗ m ⊙ᵣ b₁)).map (BimoduleCategory.middleAssocIso a₂ n b₂).hom ≫
        (e.inv.app (a₁ ⊙ₗ m ⊙ᵣ b₁)).app (a₂ ⊙ₗ n ⊙ᵣ b₂) =
        (e.inv.app ((a₁ ⊙ₗ m) ⊙ᵣ b₁)).app ((a₂ ⊙ₗ n) ⊙ᵣ b₂) ≫
          (E.functor.map (BimoduleCategory.middleAssocIso a₁ m b₁).hom).app ((a₂ ⊙ₗ n) ⊙ᵣ b₂) ≫
          (E.functor.obj (a₁ ⊙ₗ m ⊙ᵣ b₁)).map (BimoduleCategory.middleAssocIso a₂ n b₂).hom := by
      rw [(e.inv.app (a₁ ⊙ₗ m ⊙ᵣ b₁)).naturality, ← Category.assoc, NatTrans.naturality_app,
        Category.assoc]
    have h3 : TA.functor.obj (a₁, a₂) ⊴ₗ (e.hom.app (m ⊙ᵣ b₁)).app (n ⊙ᵣ b₂) ≫
        TA.functor.obj (a₁, a₂) ⊴ₗ ((e.inv.app (m ⊙ᵣ b₁)).app (n ⊙ᵣ b₂) ≫
          (E.rightIso m n b₁ b₂).hom ≫ (e.hom.app m).app n ⊵ᵣ TB.functor.obj (b₁, b₂)) =
        TA.functor.obj (a₁, a₂) ⊴ₗ (E.rightIso m n b₁ b₂).hom ≫
          TA.functor.obj (a₁, a₂) ⊴ₗ ((e.hom.app m).app n ⊵ᵣ TB.functor.obj (b₁, b₂)) := by
      simp [← MonoidalLeftAction.actionHomRight_comp]
    have h5 : (e.hom.app (a₁ ⊙ₗ m)).app (a₂ ⊙ₗ n) ⊵ᵣ TB.functor.obj (b₁, b₂) ≫
        ((e.inv.app (a₁ ⊙ₗ m)).app (a₂ ⊙ₗ n) ≫ (E.leftIso a₁ a₂ m n).hom ≫
          TA.functor.obj (a₁, a₂) ⊴ₗ (e.hom.app m).app n) ⊵ᵣ TB.functor.obj (b₁, b₂) =
        (E.leftIso a₁ a₂ m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂) ≫
          (TA.functor.obj (a₁, a₂) ⊴ₗ (e.hom.app m).app n) ⊵ᵣ TB.functor.obj (b₁, b₂) := by
      simp [← MonoidalRightAction.comp_actionHomLeft]
    have h6 : (BimoduleCategory.middleAssocIso (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n)
          (TB.functor.obj (b₁, b₂))).hom ≫
        TA.functor.obj (a₁, a₂) ⊴ₗ ((e.hom.app m).app n ⊵ᵣ TB.functor.obj (b₁, b₂)) =
        (TA.functor.obj (a₁, a₂) ⊴ₗ (e.hom.app m).app n) ⊵ᵣ TB.functor.obj (b₁, b₂) ≫
          (BimoduleCategory.middleAssocIso (TA.functor.obj (a₁, a₂)) ((F.obj m).obj n)
            (TB.functor.obj (b₁, b₂))).hom := by
      have := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 (TA.functor.obj (a₁, a₂)))
        ((e.hom.app m).app n) (𝟙 (TB.functor.obj (b₁, b₂)))
      simp only [MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id] at this
      exact this.symm
    dsimp only
    simp only [Category.assoc]
    rw [reassoc_of% h2, h3, reassoc_of% h1, h6, reassoc_of% h5]

/-- Carrying an external product along an isomorphism keeps the source functor's values up
to the isomorphism: the new functor is the given one. -/
theorem ExternalProduct.ofIso_functor (E : ExternalProduct M N TA TB P)
    {F : M.carrier ⥤ N.carrier ⥤ P.carrier} (e : E.functor ≅ F) : (E.ofIso e).functor = F :=
  rfl

/-- At the unit objects the left comparison isomorphism of an external product is the
composite of the unitors,
`(𝟙 ⊙ₗ m) ⊠ (𝟙 ⊙ₗ n) ≅ m ⊠ n ≅ 𝟙 ⊙ₗ (m ⊠ n) ≅ (𝟙 ⊠ 𝟙) ⊙ₗ (m ⊠ n)`. -/
theorem ExternalProduct.leftIso_unit_hom (E : ExternalProduct M N TA TB P) (m : M.carrier)
    (n : N.carrier) :
    (E.leftIso (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) m n).hom =
      (E.functor.map (λₗ m).hom).app (𝟙_ A₂.carrier ⊙ₗ n) ≫ (E.functor.obj m).map (λₗ n).hom ≫
        (λₗ ((E.functor.obj m).obj n)).inv ≫ (ε TA.functor ⊵ₗ (E.functor.obj m).obj n) := by
  have h := E.leftIso_unitality m n
  have h' : (η TA.functor ⊵ₗ (E.functor.obj m).obj n) ≫ (λₗ ((E.functor.obj m).obj n)).hom ≫
      (λₗ ((E.functor.obj m).obj n)).inv ≫ (ε TA.functor ⊵ₗ (E.functor.obj m).obj n) = 𝟙 _ := by
    rw [Iso.hom_inv_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft, Functor.Monoidal.η_ε,
      MonoidalLeftAction.id_actionHomLeft]
  rw [← reassoc_of% h, h']
  exact (Category.comp_id _).symm

/-- At the unit objects the right comparison isomorphism of an external product is the
composite of the unitors,
`(m ⊙ᵣ 𝟙) ⊠ (n ⊙ᵣ 𝟙) ≅ m ⊠ n ≅ (m ⊠ n) ⊙ᵣ 𝟙 ≅ (m ⊠ n) ⊙ᵣ (𝟙 ⊠ 𝟙)`. -/
theorem ExternalProduct.rightIso_unit_hom (E : ExternalProduct M N TA TB P) (m : M.carrier)
    (n : N.carrier) :
    (E.rightIso m n (𝟙_ B₁.carrier) (𝟙_ B₂.carrier)).hom =
      (E.functor.map (ρᵣ m).hom).app (n ⊙ᵣ 𝟙_ B₂.carrier) ≫ (E.functor.obj m).map (ρᵣ n).hom ≫
        (ρᵣ ((E.functor.obj m).obj n)).inv ≫ ((E.functor.obj m).obj n ⊴ᵣ ε TB.functor) := by
  have h := E.rightIso_unitality m n
  have h' : ((E.functor.obj m).obj n ⊴ᵣ η TB.functor) ≫ (ρᵣ ((E.functor.obj m).obj n)).hom ≫
      (ρᵣ ((E.functor.obj m).obj n)).inv ≫ ((E.functor.obj m).obj n ⊴ᵣ ε TB.functor) = 𝟙 _ := by
    rw [Iso.hom_inv_id_assoc, ← MonoidalRightAction.actionHomRight_comp, Functor.Monoidal.η_ε,
      MonoidalRightAction.actionHomRight_id]
  rw [← reassoc_of% h, h']
  exact (Category.comp_id _).symm

/-- The comparison isomorphisms at the unit objects are determined by the functor: for two
external products with isomorphic functors, the left comparison isomorphism of the second
at the unit objects is the one of the first, carried along the isomorphism. -/
theorem ExternalProduct.leftIso_unit_eq_ofIso (E E' : ExternalProduct M N TA TB P)
    (e : E.functor ≅ E'.functor) (m : M.carrier) (n : N.carrier) :
    (E'.leftIso (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) m n).hom =
      ((E.ofIso e).leftIso (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) m n).hom :=
  (E'.leftIso_unit_hom m n).trans ((E.ofIso e).leftIso_unit_hom m n).symm

/-- The comparison isomorphisms at the unit objects are determined by the functor: for two
external products with isomorphic functors, the right comparison isomorphism of the second
at the unit objects is the one of the first, carried along the isomorphism. -/
theorem ExternalProduct.rightIso_unit_eq_ofIso (E E' : ExternalProduct M N TA TB P)
    (e : E.functor ≅ E'.functor) (m : M.carrier) (n : N.carrier) :
    (E'.rightIso m n (𝟙_ B₁.carrier) (𝟙_ B₂.carrier)).hom =
      ((E.ofIso e).rightIso m n (𝟙_ B₁.carrier) (𝟙_ B₂.carrier)).hom :=
  (E'.rightIso_unit_hom m n).trans ((E.ofIso e).rightIso_unit_hom m n).symm

/-- Carrying an external product along the identity isomorphism of its functor gives it
back. -/
theorem ExternalProduct.ofIso_refl (E : ExternalProduct M N TA TB P) :
    E.ofIso (Iso.refl E.functor) = E := by
  cases E
  simp only [ofIso]
  congr <;> (funext; ext; simp)

/-- The comparison isomorphisms at the unit objects cannot be rescaled: for two external
products with isomorphic functors and a scalar `c ≠ 1`, the left comparison isomorphism of
the second at the unit objects is not `c` times the one carried over from the first, unless
`m ⊠ n` is a zero object. -/
theorem ExternalProduct.leftIso_unit_ne_smul (E E' : ExternalProduct M N TA TB P)
    (e : E.functor ≅ E'.functor) {m : M.carrier} {n : N.carrier}
    (hmn : ¬ IsZero ((E.functor.obj m).obj n)) {c : k} (hc : c ≠ 1) :
    (E'.leftIso (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) m n).hom ≠
      c • ((E.ofIso e).leftIso (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) m n).hom := by
  intro h
  rw [leftIso_unit_eq_ofIso E E' e] at h
  have h0 : (1 - c) • ((E.ofIso e).leftIso (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) m n).hom = 0 := by
    rw [sub_smul, one_smul, ← h, sub_self]
  have h1 : ((E.ofIso e).leftIso (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) m n).hom = 0 :=
    (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm hc))
  have hz : IsZero ((E'.functor.obj (𝟙_ A₁.carrier ⊙ₗ m)).obj (𝟙_ A₂.carrier ⊙ₗ n)) := by
    rw [IsZero.iff_id_eq_zero]
    have h2 := ((E.ofIso e).leftIso (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) m n).hom_inv_id
    rw [h1, zero_comp] at h2
    exact h2.symm
  exact hmn (hz.of_iso ((e.app m).app n ≪≫ (E'.functor.mapIso (λₗ m).symm).app n ≪≫
    (E'.functor.obj (𝟙_ A₁.carrier ⊙ₗ m)).mapIso (λₗ n).symm))

/-- The functor of an external product vanishes at no pair of objects at which some functor
cocontinuous and linear in each variable, with values in a locally presentable linear
category, does not vanish. -/
theorem ExternalProduct.not_isZero_obj (E : ExternalProduct M N TA TB P) (L : Type (u + 1))
    [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
    (F : M.carrier ⥤ N.carrier ⥤ L) (hF : IsCocontinuousBilinear k F) {m : M.carrier}
    {n : N.carrier} (h : ¬ IsZero ((F.obj m).obj n)) : ¬ IsZero ((E.functor.obj m).obj n) := by
  intro hE
  obtain ⟨G, hG, ⟨e⟩⟩ := E.exists_factorization L F hF
  exact h ((hG.isZero_obj k hE).of_iso ((e.app m).app n).symm)

/-- An external product is unique up to equivalence: two presentations of products of the
same two bimodule categories differ by a cocontinuous linear equivalence of the underlying
categories that matches the two functors `(m, n) ↦ m ⊠ n`. -/
theorem ExternalProduct.exists_equivalence {A' B' : TensCat k}
    {TA' : TensCat.Product A₁ A₂ A'} {TB' : TensCat.Product B₁ B₂ B'}
    {P' : BimodCatB A' B'} (E : ExternalProduct M N TA TB P)
    (E' : ExternalProduct M N TA' TB' P') :
    ∃ e : P.carrier ≌ P'.carrier, IsCocontinuousLinear k e.functor ∧
      Nonempty (E.functor ⋙ (Functor.whiskeringRight _ _ _).obj e.functor ≅ E'.functor) :=
  E.isDeligneKellyProduct.exists_equivalence k E'.isDeligneKellyProduct

/-- In an external product of the identity bimodule categories of `A₁` and `A₂`, every
value is obtained from the value at the unit objects by the action of a product object:
`a₁ ⊠ a₂ ≅ TA (a₁, a₂) ⊙ₗ (𝟙 ⊠ 𝟙)`. -/
theorem ExternalProduct.nonempty_iso_of_regular {TA TB : TensCat.Product A₁ A₂ A}
    {P : BimodCatB A A}
    (E : ExternalProduct (BimodCatB.regular A₁) (BimodCatB.regular A₂) TA TB P)
    (a₁ : A₁.carrier) (a₂ : A₂.carrier) :
    Nonempty ((E.functor.obj a₁).obj a₂ ≅
      TA.functor.obj (a₁, a₂) ⊙ₗ (E.functor.obj (𝟙_ A₁.carrier)).obj (𝟙_ A₂.carrier)) :=
  ⟨(E.functor.mapIso (show a₁ ≅ (a₁ ⊗ 𝟙_ A₁.carrier : A₁.carrier) from (ρ_ a₁).symm)).app a₂ ≪≫
    (E.functor.obj (a₁ ⊗ 𝟙_ A₁.carrier : A₁.carrier)).mapIso
      (show a₂ ≅ (a₂ ⊗ 𝟙_ A₂.carrier : A₂.carrier) from (ρ_ a₂).symm) ≪≫
      E.leftIso a₁ a₂ (𝟙_ A₁.carrier) (𝟙_ A₂.carrier)⟩

end Laws

section Determined

variable {B₁ B₂ B : TensCat k} {M : BimodCatB A₁ B₁}
  {N : BimodCatB A₂ B₂} {TA : TensCat.Product A₁ A₂ A}
  {TB : TensCat.Product B₁ B₂ B} {P : BimodCatB A B}

/-- The type of the families of isomorphisms `K (a₁ ⊠ a₂) (m ⊠ n) ≅ (a₁ ⊙ₗ m) ⊠ (a₂ ⊙ₗ n)`
that compare a functor of two variables `K : A ⥤ P ⥤ P` with the left actions on the factors
of the external product `E`. -/
abbrev ExternalProduct.LeftActionComparison (E : ExternalProduct M N TA TB P)
    (K : A.carrier ⥤ P.carrier ⥤ P.carrier) : Type (u + 1) :=
  ∀ (a₁ : A₁.carrier) (a₂ : A₂.carrier) (m : M.carrier) (n : N.carrier),
    (K.obj (TA.functor.obj (a₁, a₂))).obj ((E.functor.obj m).obj n) ≅
      (E.functor.obj (a₁ ⊙ₗ m)).obj (a₂ ⊙ₗ n)

/-- The naturality in the four variables of a family of isomorphisms
`K (a₁ ⊠ a₂) (m ⊠ n) ≅ (a₁ ⊙ₗ m) ⊠ (a₂ ⊙ₗ n)`. -/
def ExternalProduct.IsNaturalLeftActionComparison (E : ExternalProduct M N TA TB P)
    (K : A.carrier ⥤ P.carrier ⥤ P.carrier) (θ : E.LeftActionComparison K) : Prop :=
  ∀ {a₁ a₁' : A₁.carrier} {a₂ a₂' : A₂.carrier} {m m' : M.carrier} {n n' : N.carrier}
    (f₁ : a₁ ⟶ a₁') (f₂ : a₂ ⟶ a₂') (g : m ⟶ m') (h : n ⟶ n'),
    (K.map (TA.functor.map (Prod.mkHom f₁ f₂))).app ((E.functor.obj m).obj n) ≫
        (K.obj (TA.functor.obj (a₁', a₂'))).map
            ((E.functor.map g).app n ≫ (E.functor.obj m').map h) ≫
          (θ a₁' a₂' m' n').hom =
      (θ a₁ a₂ m n).hom ≫ (E.functor.map (f₁ ⊙ₗₘ g)).app (a₂ ⊙ₗ n) ≫
        (E.functor.obj (a₁' ⊙ₗ m')).map (f₂ ⊙ₗₘ h)

/-- The left action on an external product is determined by the left actions on the factors:
a functor of two variables `K : A ⥤ P ⥤ P`, cocontinuous and linear in each variable, whose
value at the objects `a₁ ⊠ a₂` and `m ⊠ n` is `(a₁ ⊙ₗ m) ⊠ (a₂ ⊙ₗ n)`, naturally in the four
variables, is isomorphic to the left action of `A` on `P`, by an isomorphism that is the
comparison isomorphism of `E` at these objects. The naturality of the comparison
isomorphisms of `E` enters. -/
theorem ExternalProduct.exists_iso_curriedLeftAction (E : ExternalProduct M N TA TB P)
    (K : A.carrier ⥤ P.carrier ⥤ P.carrier) (hK : IsCocontinuousBilinear k K)
    (θ : E.LeftActionComparison K) (hθ : E.IsNaturalLeftActionComparison K θ) :
    ∃ i : K ≅ MonoidalLeftAction.curriedAction A.carrier P.carrier,
      ∀ (a₁ : A₁.carrier) (a₂ : A₂.carrier) (m : M.carrier) (n : N.carrier),
        (i.hom.app (TA.functor.obj (a₁, a₂))).app ((E.functor.obj m).obj n) =
          (θ a₁ a₂ m n).hom ≫ (E.leftIso a₁ a₂ m n).hom := by
  have := P.isLocallyPresentable
  have hT : ∀ {a₁ a₁' : A₁.carrier} {a₂ a₂' : A₂.carrier} (f₁ : a₁ ⟶ a₁') (f₂ : a₂ ⟶ a₂'),
      ((Functor.curry.obj TA.functor).map f₁).app a₂ ≫
          ((Functor.curry.obj TA.functor).obj a₁').map f₂ =
        TA.functor.map (Prod.mkHom f₁ f₂) := by
    intro a₁ a₁' a₂ a₂' f₁ f₂
    simp [← Functor.map_comp]
  refine (TA.isDeligneKellyProduct.exists_iso_app₂ E.isDeligneKellyProduct hK
    P.leftAction_bilinear (fun a₁ a₂ m n => θ a₁ a₂ m n ≪≫ E.leftIso a₁ a₂ m n) ?_ ?_)
  · intro a₁ a₁' a₂ a₂' f₁ f₂ m n
    have h1 := hθ f₁ f₂ (𝟙 m) (𝟙 n)
    have h2 := E.leftIso_naturality f₁ f₂ (𝟙 m) (𝟙 n)
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h1 h2
    rw [hT]
    change (K.map (TA.functor.map (Prod.mkHom f₁ f₂))).app ((E.functor.obj m).obj n) ≫
        (θ a₁' a₂' m n).hom ≫ (E.leftIso a₁' a₂' m n).hom =
      ((θ a₁ a₂ m n).hom ≫ (E.leftIso a₁ a₂ m n).hom) ≫
        (TA.functor.map (Prod.mkHom f₁ f₂) ⊵ₗ (E.functor.obj m).obj n)
    rw [reassoc_of% h1, h2, Category.assoc, MonoidalLeftAction.actionHom_id]
  · intro a₁ a₂ m m' n n' g h
    have h1 := hθ (𝟙 a₁) (𝟙 a₂) g h
    have h2 := E.leftIso_naturality (𝟙 a₁) (𝟙 a₂) g h
    have hid : TA.functor.map (Prod.mkHom (𝟙 a₁) (𝟙 a₂)) = 𝟙 _ := by
      rw [← TA.functor.map_id]
      rfl
    rw [hid] at h1 h2
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      MonoidalLeftAction.id_actionHom] at h1 h2
    change (K.obj (TA.functor.obj (a₁, a₂))).map
          ((E.functor.map g).app n ≫ (E.functor.obj m').map h) ≫
        (θ a₁ a₂ m' n').hom ≫ (E.leftIso a₁ a₂ m' n').hom =
      ((θ a₁ a₂ m n).hom ≫ (E.leftIso a₁ a₂ m n).hom) ≫
        (TA.functor.obj (a₁, a₂) ⊴ₗ ((E.functor.map g).app n ≫ (E.functor.obj m').map h))
    rw [reassoc_of% h1, h2, Category.assoc]

/-- The type of the families of isomorphisms `K (b₁ ⊠ b₂) (m ⊠ n) ≅ (m ⊙ᵣ b₁) ⊠ (n ⊙ᵣ b₂)`
that compare a functor of two variables `K : B ⥤ P ⥤ P` with the right actions on the
factors of the external product `E`. -/
abbrev ExternalProduct.RightActionComparison (E : ExternalProduct M N TA TB P)
    (K : B.carrier ⥤ P.carrier ⥤ P.carrier) : Type (u + 1) :=
  ∀ (b₁ : B₁.carrier) (b₂ : B₂.carrier) (m : M.carrier) (n : N.carrier),
    (K.obj (TB.functor.obj (b₁, b₂))).obj ((E.functor.obj m).obj n) ≅
      (E.functor.obj (m ⊙ᵣ b₁)).obj (n ⊙ᵣ b₂)

/-- The naturality in the four variables of a family of isomorphisms
`K (b₁ ⊠ b₂) (m ⊠ n) ≅ (m ⊙ᵣ b₁) ⊠ (n ⊙ᵣ b₂)`. -/
def ExternalProduct.IsNaturalRightActionComparison (E : ExternalProduct M N TA TB P)
    (K : B.carrier ⥤ P.carrier ⥤ P.carrier) (θ : E.RightActionComparison K) : Prop :=
  ∀ {b₁ b₁' : B₁.carrier} {b₂ b₂' : B₂.carrier} {m m' : M.carrier} {n n' : N.carrier}
    (f₁ : b₁ ⟶ b₁') (f₂ : b₂ ⟶ b₂') (g : m ⟶ m') (h : n ⟶ n'),
    (K.map (TB.functor.map (Prod.mkHom f₁ f₂))).app ((E.functor.obj m).obj n) ≫
        (K.obj (TB.functor.obj (b₁', b₂'))).map
            ((E.functor.map g).app n ≫ (E.functor.obj m').map h) ≫
          (θ b₁' b₂' m' n').hom =
      (θ b₁ b₂ m n).hom ≫ (E.functor.map (g ⊙ᵣₘ f₁)).app (n ⊙ᵣ b₂) ≫
        (E.functor.obj (m' ⊙ᵣ b₁')).map (h ⊙ᵣₘ f₂)

/-- The right action on an external product is determined by the right actions on the
factors: a functor of two variables `K : B ⥤ P ⥤ P`, cocontinuous and linear in each
variable, whose value at the objects `b₁ ⊠ b₂` and `m ⊠ n` is `(m ⊙ᵣ b₁) ⊠ (n ⊙ᵣ b₂)`,
naturally in the four variables, is isomorphic to the right action of `B` on `P`, by an
isomorphism that is the comparison isomorphism of `E` at these objects. -/
theorem ExternalProduct.exists_iso_curriedRightAction (E : ExternalProduct M N TA TB P)
    (K : B.carrier ⥤ P.carrier ⥤ P.carrier) (hK : IsCocontinuousBilinear k K)
    (θ : E.RightActionComparison K) (hθ : E.IsNaturalRightActionComparison K θ) :
    ∃ i : K ≅ MonoidalRightAction.curriedAction B.carrier P.carrier,
      ∀ (b₁ : B₁.carrier) (b₂ : B₂.carrier) (m : M.carrier) (n : N.carrier),
        (i.hom.app (TB.functor.obj (b₁, b₂))).app ((E.functor.obj m).obj n) =
          (θ b₁ b₂ m n).hom ≫ (E.rightIso m n b₁ b₂).hom := by
  have := P.isLocallyPresentable
  have hT : ∀ {b₁ b₁' : B₁.carrier} {b₂ b₂' : B₂.carrier} (f₁ : b₁ ⟶ b₁') (f₂ : b₂ ⟶ b₂'),
      ((Functor.curry.obj TB.functor).map f₁).app b₂ ≫
          ((Functor.curry.obj TB.functor).obj b₁').map f₂ =
        TB.functor.map (Prod.mkHom f₁ f₂) := by
    intro b₁ b₁' b₂ b₂' f₁ f₂
    simp [← Functor.map_comp]
  refine (TB.isDeligneKellyProduct.exists_iso_app₂ E.isDeligneKellyProduct hK
    P.rightAction_bilinear (fun b₁ b₂ m n => θ b₁ b₂ m n ≪≫ E.rightIso m n b₁ b₂) ?_ ?_)
  · intro b₁ b₁' b₂ b₂' f₁ f₂ m n
    have h1 := hθ f₁ f₂ (𝟙 m) (𝟙 n)
    have h2 := E.rightIso_naturality (𝟙 m) (𝟙 n) f₁ f₂
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h1 h2
    rw [hT]
    change (K.map (TB.functor.map (Prod.mkHom f₁ f₂))).app ((E.functor.obj m).obj n) ≫
        (θ b₁' b₂' m n).hom ≫ (E.rightIso m n b₁' b₂').hom =
      ((θ b₁ b₂ m n).hom ≫ (E.rightIso m n b₁ b₂).hom) ≫
        ((E.functor.obj m).obj n ⊴ᵣ TB.functor.map (Prod.mkHom f₁ f₂))
    rw [reassoc_of% h1, h2, Category.assoc, MonoidalRightAction.id_actionHom]
  · intro b₁ b₂ m m' n n' g h
    have h1 := hθ (𝟙 b₁) (𝟙 b₂) g h
    have h2 := E.rightIso_naturality g h (𝟙 b₁) (𝟙 b₂)
    have hid : TB.functor.map (Prod.mkHom (𝟙 b₁) (𝟙 b₂)) = 𝟙 _ := by
      rw [← TB.functor.map_id]
      rfl
    rw [hid] at h1 h2
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      MonoidalRightAction.actionHom_id] at h1 h2
    change (K.obj (TB.functor.obj (b₁, b₂))).map
          ((E.functor.map g).app n ≫ (E.functor.obj m').map h) ≫
        (θ b₁ b₂ m' n').hom ≫ (E.rightIso m' n' b₁ b₂).hom =
      ((θ b₁ b₂ m n).hom ≫ (E.rightIso m n b₁ b₂).hom) ≫
        (((E.functor.map g).app n ≫ (E.functor.obj m').map h) ⊵ᵣ TB.functor.obj (b₁, b₂))
    rw [reassoc_of% h1, h2, Category.assoc]

/-- The property of a family of morphisms `ν x y p : (x ⊗ y) ⊙ₗ p ⟶ x ⊙ₗ (y ⊙ₗ p)` on an
external product `E`: it is natural in the three variables, and the comparison isomorphisms
of `E` carry the pairs of associators of the left actions on `M` and on `N` to it. The second
clause is the associativity law of the left comparison isomorphisms, for `ν` in place of the
associator of the left action on `P`. -/
def ExternalProduct.IsLeftActionAssoc (E : ExternalProduct M N TA TB P)
    (ν : ∀ (x y : A.carrier) (p : P.carrier), (x ⊗ y) ⊙ₗ p ⟶ x ⊙ₗ y ⊙ₗ p) : Prop :=
  (∀ {x x' y y' : A.carrier} {p p' : P.carrier} (f : x ⟶ x') (g : y ⟶ y') (h : p ⟶ p'),
      ((f ⊗ₘ g) ⊙ₗₘ h) ≫ ν x' y' p' = ν x y p ≫ (f ⊙ₗₘ g ⊙ₗₘ h)) ∧
    ∀ (a₁ a₁' : A₁.carrier) (a₂ a₂' : A₂.carrier) (m : M.carrier) (n : N.carrier),
      (E.functor.map (αₗ a₁ a₁' m).hom).app ((a₂ ⊗ a₂') ⊙ₗ n) ≫
          (E.functor.obj (a₁ ⊙ₗ a₁' ⊙ₗ m)).map (αₗ a₂ a₂' n).hom ≫
            (E.leftIso a₁ a₂ (a₁' ⊙ₗ m) (a₂' ⊙ₗ n)).hom ≫
              (TA.functor.obj (a₁, a₂) ⊴ₗ (E.leftIso a₁' a₂' m n).hom) =
        (E.leftIso (a₁ ⊗ a₁') (a₂ ⊗ a₂') m n).hom ≫
          (δ TA.functor (a₁, a₂) (a₁', a₂') ⊵ₗ (E.functor.obj m).obj n) ≫
            ν (TA.functor.obj (a₁, a₂)) (TA.functor.obj (a₁', a₂')) ((E.functor.obj m).obj n)

/-- The associator of the left action on an external product is determined by those of the
factors: a family of morphisms `(x ⊗ y) ⊙ₗ p ⟶ x ⊙ₗ (y ⊙ₗ p)` is natural and is the image
under the comparison isomorphisms of the pairs of associators of the left actions on `M`
and on `N` exactly when it is the associator of the left action on `P`. -/
theorem ExternalProduct.isLeftActionAssoc_iff (E : ExternalProduct M N TA TB P)
    (ν : ∀ (x y : A.carrier) (p : P.carrier), (x ⊗ y) ⊙ₗ p ⟶ x ⊙ₗ y ⊙ₗ p) :
    E.IsLeftActionAssoc ν ↔ ∀ (x y : A.carrier) (p : P.carrier), ν x y p = (αₗ x y p).hom := by
  have := P.isLocallyPresentable
  have hα : E.IsLeftActionAssoc fun x y p => (αₗ x y p).hom :=
    ⟨fun f g h => MonoidalLeftAction.actionAssocIso_hom_naturality f g h,
      fun a₁ a₁' a₂ a₂' m n => E.leftIso_associativity a₁ a₁' a₂ a₂' m n⟩
  refine ⟨fun hν x y p => ?_, fun h => ?_⟩
  · have nat₁ : ∀ (ν : ∀ (x y : A.carrier) (p : P.carrier), (x ⊗ y) ⊙ₗ p ⟶ x ⊙ₗ y ⊙ₗ p),
        E.IsLeftActionAssoc ν → ∀ {x x' : A.carrier} (f : x ⟶ x') (y : A.carrier)
          (p : P.carrier), ((f ▷ y) ⊵ₗ p) ≫ ν x' y p = ν x y p ≫ (f ⊵ₗ (y ⊙ₗ p)) := by
      intro ν hν x x' f y p
      have h := hν.1 f (𝟙 y) (𝟙 p)
      rw [tensorHom_id, MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHom,
        MonoidalLeftAction.actionHomRight_id, MonoidalLeftAction.actionHom_id] at h
      exact h
    have nat₂ : ∀ (ν : ∀ (x y : A.carrier) (p : P.carrier), (x ⊗ y) ⊙ₗ p ⟶ x ⊙ₗ y ⊙ₗ p),
        E.IsLeftActionAssoc ν → ∀ (x : A.carrier) {y y' : A.carrier} (g : y ⟶ y')
          (p : P.carrier), ((x ◁ g) ⊵ₗ p) ≫ ν x y' p = ν x y p ≫ (x ⊴ₗ (g ⊵ₗ p)) := by
      intro ν hν x y y' g p
      have h := hν.1 (𝟙 x) g (𝟙 p)
      rw [id_tensorHom, MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHom_id,
        MonoidalLeftAction.id_actionHom] at h
      exact h
    have nat₃ : ∀ (ν : ∀ (x y : A.carrier) (p : P.carrier), (x ⊗ y) ⊙ₗ p ⟶ x ⊙ₗ y ⊙ₗ p),
        E.IsLeftActionAssoc ν → ∀ (x y : A.carrier) {p p' : P.carrier} (h : p ⟶ p'),
          ((x ⊗ y) ⊴ₗ h) ≫ ν x y p' = ν x y p ≫ (x ⊴ₗ (y ⊴ₗ h)) := by
      intro ν hν x y p p' f
      have h := hν.1 (𝟙 x) (𝟙 y) f
      rw [tensorHom_id, id_whiskerRight, MonoidalLeftAction.id_actionHom,
        MonoidalLeftAction.id_actionHom, MonoidalLeftAction.id_actionHom] at h
      exact h
    refine PrTensorLemmas.leftActionAssoc_ext (TA := Functor.curry.obj TA.functor)
      TA.isDeligneKellyProduct E.isDeligneKellyProduct
      A.isPrTensor.isCocontinuousBilinear_curriedTensor P.leftAction_bilinear ν
      (fun x y p => (αₗ x y p).hom) (nat₁ ν hν) (nat₂ ν hν) (nat₃ ν hν) (nat₁ _ hα)
      (nat₂ _ hα) (nat₃ _ hα) ?_ x y p
    intro a₁ a₂ a₁' a₂' m n
    have h' := (hν.2 a₁ a₁' a₂ a₂' m n).symm.trans (E.leftIso_associativity a₁ a₁' a₂ a₂' m n)
    exact (cancel_epi _).1 ((cancel_epi _).1 h')
  · have hν : ν = fun x y p => (αₗ x y p).hom := by
      funext x y p
      exact h x y p
    rw [hν]
    exact hα

/-- The property of a family of morphisms `ν p y z : p ⊙ᵣ (y ⊗ z) ⟶ (p ⊙ᵣ y) ⊙ᵣ z` on an
external product `E`: it is natural in the three variables, and the comparison isomorphisms
of `E` carry the pairs of associators of the right actions on `M` and on `N` to it. The
second clause is the associativity law of the right comparison isomorphisms, for `ν` in place
of the associator of the right action on `P`. -/
def ExternalProduct.IsRightActionAssoc (E : ExternalProduct M N TA TB P)
    (ν : ∀ (p : P.carrier) (y z : B.carrier), p ⊙ᵣ (y ⊗ z) ⟶ (p ⊙ᵣ y) ⊙ᵣ z) : Prop :=
  (∀ {p p' : P.carrier} {y y' z z' : B.carrier} (f : p ⟶ p') (g : y ⟶ y') (h : z ⟶ z'),
      (f ⊙ᵣₘ (g ⊗ₘ h)) ≫ ν p' y' z' = ν p y z ≫ ((f ⊙ᵣₘ g) ⊙ᵣₘ h)) ∧
    ∀ (m : M.carrier) (n : N.carrier) (b₁ b₁' : B₁.carrier) (b₂ b₂' : B₂.carrier),
      (E.functor.map (αᵣ m b₁ b₁').hom).app (n ⊙ᵣ (b₂ ⊗ b₂')) ≫
          (E.functor.obj ((m ⊙ᵣ b₁) ⊙ᵣ b₁')).map (αᵣ n b₂ b₂').hom ≫
            (E.rightIso (m ⊙ᵣ b₁) (n ⊙ᵣ b₂) b₁' b₂').hom ≫
              ((E.rightIso m n b₁ b₂).hom ⊵ᵣ TB.functor.obj (b₁', b₂')) =
        (E.rightIso m n (b₁ ⊗ b₁') (b₂ ⊗ b₂')).hom ≫
          ((E.functor.obj m).obj n ⊴ᵣ δ TB.functor (b₁, b₂) (b₁', b₂')) ≫
            ν ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂)) (TB.functor.obj (b₁', b₂'))

/-- The associator of the right action on an external product is determined by those of the
factors: a family of morphisms `p ⊙ᵣ (y ⊗ z) ⟶ (p ⊙ᵣ y) ⊙ᵣ z` is natural and is the image
under the comparison isomorphisms of the pairs of associators of the right actions on `M`
and on `N` exactly when it is the associator of the right action on `P`. -/
theorem ExternalProduct.isRightActionAssoc_iff (E : ExternalProduct M N TA TB P)
    (ν : ∀ (p : P.carrier) (y z : B.carrier), p ⊙ᵣ (y ⊗ z) ⟶ (p ⊙ᵣ y) ⊙ᵣ z) :
    E.IsRightActionAssoc ν ↔
      ∀ (p : P.carrier) (y z : B.carrier), ν p y z = (αᵣ p y z).hom := by
  have := P.isLocallyPresentable
  have hα : E.IsRightActionAssoc fun p y z => (αᵣ p y z).hom :=
    ⟨fun f g h => MonoidalRightAction.actionAssocIso_hom_naturality f g h,
      fun m n b₁ b₁' b₂ b₂' => E.rightIso_associativity m n b₁ b₁' b₂ b₂'⟩
  refine ⟨fun hν p y z => ?_, fun h => ?_⟩
  · have nat₁ : ∀ (ν : ∀ (p : P.carrier) (y z : B.carrier), p ⊙ᵣ (y ⊗ z) ⟶ (p ⊙ᵣ y) ⊙ᵣ z),
        E.IsRightActionAssoc ν → ∀ {p p' : P.carrier} (h : p ⟶ p') (y z : B.carrier),
          (h ⊵ᵣ (y ⊗ z)) ≫ ν p' y z = ν p y z ≫ ((h ⊵ᵣ y) ⊵ᵣ z) := by
      intro ν hν p p' f y z
      have h := hν.1 f (𝟙 y) (𝟙 z)
      rw [tensorHom_id, id_whiskerRight, MonoidalRightAction.actionHom_id,
        MonoidalRightAction.actionHom_id, MonoidalRightAction.actionHom_id] at h
      exact h
    have nat₂ : ∀ (ν : ∀ (p : P.carrier) (y z : B.carrier), p ⊙ᵣ (y ⊗ z) ⟶ (p ⊙ᵣ y) ⊙ᵣ z),
        E.IsRightActionAssoc ν → ∀ (p : P.carrier) {y y' : B.carrier} (g : y ⟶ y')
          (z : B.carrier), (p ⊴ᵣ (g ▷ z)) ≫ ν p y' z = ν p y z ≫ ((p ⊴ᵣ g) ⊵ᵣ z) := by
      intro ν hν p y y' g z
      have h := hν.1 (𝟙 p) g (𝟙 z)
      rw [tensorHom_id, MonoidalRightAction.id_actionHom, MonoidalRightAction.id_actionHom,
        MonoidalRightAction.actionHom_id] at h
      exact h
    have nat₃ : ∀ (ν : ∀ (p : P.carrier) (y z : B.carrier), p ⊙ᵣ (y ⊗ z) ⟶ (p ⊙ᵣ y) ⊙ᵣ z),
        E.IsRightActionAssoc ν → ∀ (p : P.carrier) (y : B.carrier) {z z' : B.carrier}
          (f : z ⟶ z'), (p ⊴ᵣ (y ◁ f)) ≫ ν p y z' = ν p y z ≫ ((p ⊙ᵣ y) ⊴ᵣ f) := by
      intro ν hν p y z z' f
      have h := hν.1 (𝟙 p) (𝟙 y) f
      rw [id_tensorHom, MonoidalRightAction.id_actionHom, MonoidalRightAction.id_actionHom,
        MonoidalRightAction.actionHomRight_id, MonoidalRightAction.id_actionHom] at h
      exact h
    refine PrTensorLemmas.rightActionAssoc_ext (TB := Functor.curry.obj TB.functor)
      TB.isDeligneKellyProduct E.isDeligneKellyProduct
      B.isPrTensor.isCocontinuousBilinear_curriedTensor P.rightAction_bilinear ν
      (fun p y z => (αᵣ p y z).hom) (nat₁ ν hν) (nat₂ ν hν) (nat₃ ν hν) (nat₁ _ hα)
      (nat₂ _ hα) (nat₃ _ hα) ?_ p y z
    intro m n b₁ b₂ b₁' b₂'
    have h' := (hν.2 m n b₁ b₁' b₂ b₂').symm.trans (E.rightIso_associativity m n b₁ b₁' b₂ b₂')
    exact (cancel_epi _).1 ((cancel_epi _).1 h')
  · have hν : ν = fun p y z => (αᵣ p y z).hom := by
      funext p y z
      exact h p y z
    rw [hν]
    exact hα

/-- The property of a family of morphisms `μ x p y : (x ⊙ₗ p) ⊙ᵣ y ⟶ x ⊙ₗ (p ⊙ᵣ y)` on an
external product `E`: it is natural in the three variables, and the comparison isomorphisms
of `E` carry the pairs of middle associators of `M` and of `N` to it. The second clause is
the middle law of an external product, for `μ` in place of the middle associator of `P`. -/
def ExternalProduct.IsMiddleAssoc (E : ExternalProduct M N TA TB P)
    (μ : ∀ (x : A.carrier) (p : P.carrier) (y : B.carrier),
      (x ⊙ₗ p) ⊙ᵣ y ⟶ x ⊙ₗ (p ⊙ᵣ y)) : Prop :=
  (∀ {x x' : A.carrier} {p p' : P.carrier} {y y' : B.carrier} (f : x ⟶ x') (g : p ⟶ p')
      (h : y ⟶ y'), ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ μ x' p' y' = μ x p y ≫ (f ⊙ₗₘ (g ⊙ᵣₘ h))) ∧
    ∀ (a₁ : A₁.carrier) (a₂ : A₂.carrier) (m : M.carrier) (n : N.carrier) (b₁ : B₁.carrier)
      (b₂ : B₂.carrier),
      (E.functor.map (BimoduleCategory.middleAssocIso a₁ m b₁).hom).app ((a₂ ⊙ₗ n) ⊙ᵣ b₂) ≫
          (E.functor.obj (a₁ ⊙ₗ m ⊙ᵣ b₁)).map (BimoduleCategory.middleAssocIso a₂ n b₂).hom ≫
            (E.leftIso a₁ a₂ (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).hom ≫
              (TA.functor.obj (a₁, a₂) ⊴ₗ (E.rightIso m n b₁ b₂).hom) =
        (E.rightIso (a₁ ⊙ₗ m) (a₂ ⊙ₗ n) b₁ b₂).hom ≫
          ((E.leftIso a₁ a₂ m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂)) ≫
            μ (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂))

/-- The middle associator of an external product is determined by those of the factors: a
family of morphisms `(x ⊙ₗ p) ⊙ᵣ y ⟶ x ⊙ₗ (p ⊙ᵣ y)` is natural and is the image under the
comparison isomorphisms of the pairs of middle associators of `M` and of `N` exactly when it
is the middle associator of `P`. -/
theorem ExternalProduct.isMiddleAssoc_iff (E : ExternalProduct M N TA TB P)
    (μ : ∀ (x : A.carrier) (p : P.carrier) (y : B.carrier),
      (x ⊙ₗ p) ⊙ᵣ y ⟶ x ⊙ₗ (p ⊙ᵣ y)) :
    E.IsMiddleAssoc μ ↔ ∀ (x : A.carrier) (p : P.carrier) (y : B.carrier),
      μ x p y = (BimoduleCategory.middleAssocIso x p y).hom := by
  have := P.isLocallyPresentable
  have hα : E.IsMiddleAssoc fun x p y => (BimoduleCategory.middleAssocIso x p y).hom :=
    ⟨fun f g h => BimoduleCategory.middleAssocIso_hom_naturality f g h,
      fun a₁ a₂ m n b₁ b₂ => E.middle a₁ a₂ m n b₁ b₂⟩
  refine ⟨fun hμ x p y => ?_, fun h => ?_⟩
  · have nat₁ : ∀ (μ : ∀ (x : A.carrier) (p : P.carrier) (y : B.carrier),
        (x ⊙ₗ p) ⊙ᵣ y ⟶ x ⊙ₗ (p ⊙ᵣ y)), E.IsMiddleAssoc μ →
          ∀ {x x' : A.carrier} (f : x ⟶ x') (p : P.carrier) (y : B.carrier),
            ((f ⊵ₗ p) ⊵ᵣ y) ≫ μ x' p y = μ x p y ≫ (f ⊵ₗ (p ⊙ᵣ y)) := by
      intro μ hμ x x' f p y
      have h := hμ.1 f (𝟙 p) (𝟙 y)
      rw [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
        MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
        MonoidalLeftAction.actionHom_id] at h
      exact h
    have nat₂ : ∀ (μ : ∀ (x : A.carrier) (p : P.carrier) (y : B.carrier),
        (x ⊙ₗ p) ⊙ᵣ y ⟶ x ⊙ₗ (p ⊙ᵣ y)), E.IsMiddleAssoc μ →
          ∀ (x : A.carrier) {p p' : P.carrier} (g : p ⟶ p') (y : B.carrier),
            ((x ⊴ₗ g) ⊵ᵣ y) ≫ μ x p' y = μ x p y ≫ (x ⊴ₗ (g ⊵ᵣ y)) := by
      intro μ hμ x p p' g y
      have h := hμ.1 (𝟙 x) g (𝟙 y)
      rw [MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id,
        MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom] at h
      exact h
    have nat₃ : ∀ (μ : ∀ (x : A.carrier) (p : P.carrier) (y : B.carrier),
        (x ⊙ₗ p) ⊙ᵣ y ⟶ x ⊙ₗ (p ⊙ᵣ y)), E.IsMiddleAssoc μ →
          ∀ (x : A.carrier) (p : P.carrier) {y y' : B.carrier} (h : y ⟶ y'),
            ((x ⊙ₗ p) ⊴ᵣ h) ≫ μ x p y' = μ x p y ≫ (x ⊴ₗ (p ⊴ᵣ h)) := by
      intro μ hμ x p y y' f
      have h := hμ.1 (𝟙 x) (𝟙 p) f
      rw [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
        MonoidalRightAction.id_actionHom, MonoidalRightAction.id_actionHom,
        MonoidalLeftAction.id_actionHom] at h
      exact h
    refine PrTensorLemmas.middleAssoc_ext (TA := Functor.curry.obj TA.functor)
      TA.isDeligneKellyProduct (TB := Functor.curry.obj TB.functor) TB.isDeligneKellyProduct
      E.isDeligneKellyProduct P.leftAction_bilinear P.rightAction_bilinear μ
      (fun x p y => (BimoduleCategory.middleAssocIso x p y).hom) (nat₁ μ hμ) (nat₂ μ hμ)
      (nat₃ μ hμ) (nat₁ _ hα) (nat₂ _ hα) (nat₃ _ hα) ?_ x p y
    intro a₁ a₂ m n b₁ b₂
    have h' := (hμ.2 a₁ a₂ m n b₁ b₂).symm.trans (E.middle a₁ a₂ m n b₁ b₂)
    exact (cancel_epi _).1 ((cancel_epi _).1 h')
  · have hμ : μ = fun x p y => (BimoduleCategory.middleAssocIso x p y).hom := by
      funext x p y
      exact h x p y
    rw [hμ]
    exact hα

end Determined


section Vect

/-- Non-example: a functor of two variables that takes the pair of ground fields to a zero
object presents no external product of the identity bimodule categories of the category of
vector spaces, however that category is presented as a product of itself with itself; in
particular the zero functor, with its comparison isomorphisms between zero objects, presents
none. -/
theorem ExternalProduct.not_isZero_unit_vect
    {T T' : TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat
      (BrTensCat.vect k).toTensCat}
    {P : BimodCatB (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat}
    (E : ExternalProduct (BimodCatB.regular (BrTensCat.vect k).toTensCat)
      (BimodCatB.regular (BrTensCat.vect k).toTensCat) T T' P) :
    ¬ IsZero ((E.functor.obj (𝟙_ (ModuleCat.{u} k))).obj (𝟙_ (ModuleCat.{u} k))) := by
  have := (isPrTensor_moduleCat k).locallyPresentable
  refine E.not_isZero_obj (ModuleCat.{u} k) (curriedTensor (ModuleCat.{u} k))
    (isCocontinuousBilinear_curriedTensor_moduleCat k) fun h => ?_
  have h₁ : IsZero (ModuleCat.of k k) := h.of_iso (λ_ (𝟙_ (ModuleCat.{u} k))).symm
  exact PrTensorLemmas.id_moduleCat_unit_ne_zero k (h₁.eq_of_src _ _)

end Vect

section Finite

variable {B₁ B₂ B : TensCat k} {M : BimodCatB A₁ B₁} {N : BimodCatB A₂ B₂}
  {TA : TensCat.Product A₁ A₂ A} {TB : TensCat.Product B₁ B₂ B} {P : BimodCatB A B}

/-- The relation with the Deligne tensor product of finite bimodule categories,
`TensorCat.FinBimodCat.ExternalProduct`. Let `E₀` present `P₀` as the Deligne tensor product of
the finite bimodule categories `M₀` and `N₀`, and let `I : M₀ ⥤ M` and `J : N₀ ⥤ N` be right
exact linear functors to bimodule categories in the presentable setting, for example the
inclusions of the finite-dimensional modules in all modules. If `P` is abelian, a right exact
linear functor `K : P₀ ⥤ P` takes the product `m ⊠ n` of `E₀` to the product `I m ⊠ J n` of
`E`, naturally in `m` and `n`. -/
theorem ExternalProduct.exists_finite_comparison
    {C₁ C₂ C D₁ D₂ D : TensorCat.FinTensorCat.{u, u, u + 1} k}
    {M₀ : TensorCat.FinBimodCat k C₁ D₁} {N₀ : TensorCat.FinBimodCat k C₂ D₂}
    {SC : TensorCat.FinTensorCat.Product C₁ C₂ C} {SD : TensorCat.FinTensorCat.Product D₁ D₂ D}
    {P₀ : TensorCat.FinBimodCat k C D}
    (E₀ : TensorCat.FinBimodCat.ExternalProduct M₀ N₀ SC SD P₀) (E : ExternalProduct M N TA TB P)
    (hP : ∃ a : Abelian P.carrier, a.toPreadditive = P.preadditive)
    {I : M₀.carrier ⥤ M.carrier} (hI : TensorCat.IsRightExactLinear k I)
    {J : N₀.carrier ⥤ N.carrier} (hJ : TensorCat.IsRightExactLinear k J) :
    ∃ K : P₀.carrier ⥤ P.carrier, TensorCat.IsRightExactLinear k K ∧
      Nonempty (E₀.functor ⋙ (Functor.whiskeringRight _ _ _).obj K ≅
        I ⋙ E.functor ⋙ (Functor.whiskeringLeft _ _ _).obj J) := by
  have hE := E.isDeligneKellyProduct.isCocontinuousBilinear
  have key : ∀ {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X]
      {F : X ⥤ P.carrier}, IsCocontinuousLinear k F → TensorCat.IsRightExactLinear k F :=
    fun ⟨h₁, h₂, _⟩ => ⟨h₁, h₂, PreservesColimitsOfSize.preservesFiniteColimits _⟩
  exact E₀.isDeligneTensorProduct.exists_postcomp_iso hP
    ⟨fun m => hJ.comp (key (hE.1 (I.obj m))), fun n => hI.comp (key (hE.2 (J.obj n)))⟩

end Finite

section Product

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable {A₁ A₂ A B₁ B₂ B : TensCat k} {M M' : BimodCatB A₁ B₁} {N N' : BimodCatB A₂ B₂}
  {TA : TensCat.Product A₁ A₂ A} {TB : TensCat.Product B₁ B₂ B} {P P' : BimodCatB A B}
  {E : ExternalProduct M N TA TB P} {E' : ExternalProduct M' N' TA TB P'}

/-- The identity isomorphisms present the identity 2-morphism of a product of two 1-morphisms
as a product of their identity 2-morphisms. -/
theorem isProductVia_id (E : ExternalProduct M N TA TB P) :
    IsProductVia E E (𝟙 M) (𝟙 N) (𝟙 P) fun _ _ => Iso.refl _ := by
  refine ⟨?_, ?_, ?_⟩
  · intro m m' n n' f g
    simp
  · intro a₁ a₂ m n
    simp
  · intro m n b₁ b₂
    simp

/-- The identity 2-morphism of a product of two 1-morphisms is a product of their identity
2-morphisms. -/
theorem isProductFunctor_id (E : ExternalProduct M N TA TB P) :
    IsProductFunctor E E (𝟙 M) (𝟙 N) (𝟙 P) :=
  ⟨_, isProductVia_id E⟩

open Classical in
/-- Non-example: on vector spaces over a field in which `2 ≠ 0`, presented as a product of
two copies of themselves by the tensor product, the isomorphisms of `m ⊗ n` that are minus
the identity when `m` is one-dimensional and the identity otherwise do not present the
identity 2-morphism as a product of the identity 2-morphisms: they are not natural along the
inclusion of the line in the plane. -/
theorem not_isProductVia_id_neg_line [NeZero (2 : k)] :
    ¬ IsProductVia (ExternalProduct.ofProduct (PrTensorLemmas.vectProduct k))
      (ExternalProduct.ofProduct (PrTensorLemmas.vectProduct k))
      (𝟙 (BimodCatB.regular (BrTensCat.vect k).toTensCat))
      (𝟙 (BimodCatB.regular (BrTensCat.vect k).toTensCat))
      (𝟙 (BimodCatB.regular (BrTensCat.vect k).toTensCat))
      fun m n =>
        if Nonempty (m ≅ 𝟙_ (ModuleCat.{u} k)) then -Iso.refl (m ⊗ n) else Iso.refl (m ⊗ n) := by
  intro h
  have hline : Nonempty (ModuleCat.of k k ≅ 𝟙_ (ModuleCat.{u} k)) := ⟨Iso.refl _⟩
  have hplane : ¬ Nonempty (ModuleCat.of k (k × k) ≅ 𝟙_ (ModuleCat.{u} k)) := by
    rintro ⟨i⟩
    have h₁ := i.toLinearEquiv.finrank_eq
    have h₂ : Module.finrank k (k × k) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    have h₃ : Module.finrank k (𝟙_ (ModuleCat.{u} k)) = 1 := Module.finrank_self k
    rw [h₃] at h₁
    exact absurd (h₂.symm.trans h₁) (by norm_num)
  have h₁ := h.1 (ModuleCat.ofHom (LinearMap.inl k k k)) (𝟙 (𝟙_ (ModuleCat.{u} k)))
  have h₂ : ((ModuleCat.ofHom (LinearMap.inl k k k) ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{u} k))) ≫
        (𝟙 (ModuleCat.of k (k × k)) ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{u} k)))) ≫
        (if Nonempty (ModuleCat.of k (k × k) ≅ 𝟙_ (ModuleCat.{u} k)) then
          -Iso.refl (ModuleCat.of k (k × k) ⊗ 𝟙_ (ModuleCat.{u} k))
        else Iso.refl (ModuleCat.of k (k × k) ⊗ 𝟙_ (ModuleCat.{u} k))).hom =
      (if Nonempty (ModuleCat.of k k ≅ 𝟙_ (ModuleCat.{u} k)) then
          -Iso.refl (ModuleCat.of k k ⊗ 𝟙_ (ModuleCat.{u} k))
        else Iso.refl (ModuleCat.of k k ⊗ 𝟙_ (ModuleCat.{u} k))).hom ≫
        (ModuleCat.ofHom (LinearMap.inl k k k) ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{u} k))) ≫
          (𝟙 (ModuleCat.of k (k × k)) ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{u} k))) := h₁
  rw [if_pos hline, if_neg hplane] at h₂
  change _ ≫ 𝟙 _ = (-𝟙 _) ≫ _ at h₂
  rw [Category.comp_id, Preadditive.neg_comp, Category.id_comp, tensorHom_id, tensorHom_id,
    id_whiskerRight, Category.comp_id] at h₂
  have h₃ : ModuleCat.ofHom (LinearMap.inl k k k) ▷ 𝟙_ (ModuleCat.{u} k) = 0 := by
    have h₄ : (2 : k) • (ModuleCat.ofHom (LinearMap.inl k k k) ▷ 𝟙_ (ModuleCat.{u} k)) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h₂]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h₄).resolve_left (NeZero.ne 2)
  have h₄ := rightUnitor_naturality (ModuleCat.ofHom (LinearMap.inl k k k))
  rw [h₃, zero_comp] at h₄
  have h₅ : ModuleCat.ofHom (LinearMap.inl k k k) = 0 := by
    rw [← cancel_epi (ρ_ (ModuleCat.of k k)).hom, ← h₄, comp_zero]
  have h₆ : (LinearMap.inl k k k) (1 : k) = 0 :=
    congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k (k × k) => ModuleCat.Hom.hom f (1 : k))
      h₅
  exact one_ne_zero (congrArg Prod.fst h₆)

/-- Products of 2-morphisms compose: if the isomorphisms `e` present `H` as a product of `F`
and `G`, and the isomorphisms `e'` present `H'` as a product of `F'` and `G'`, then the
composites `H' (H (m ⊠ n)) ≅ H' (F m ⊠ G n) ≅ F' (F m) ⊠ G' (G n)` present `H ≫ H'` as a
product of `F ≫ F'` and `G ≫ G'`. -/
theorem IsProductVia.comp {M'' : BimodCatB A₁ B₁} {N'' : BimodCatB A₂ B₂} {P'' : BimodCatB A B}
    {E'' : ExternalProduct M'' N'' TA TB P''} {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'}
    {F' : M' ⟶ M''} {G' : N' ⟶ N''} {H' : P' ⟶ P''} {e : ProductComparison E E' F G H}
    {e' : ProductComparison E' E'' F' G' H'} (he : IsProductVia E E' F G H e)
    (he' : IsProductVia E' E'' F' G' H' e') :
    IsProductVia E E'' (F ≫ F') (G ≫ G') (H ≫ H') fun m n =>
      H'.toBimoduleFunctor.toFunctor.mapIso (e m n) ≪≫
        e' (F.toBimoduleFunctor.toFunctor.obj m) (G.toBimoduleFunctor.toFunctor.obj n) := by
  obtain ⟨hn, hl, hr⟩ := he
  obtain ⟨hn', hl', hr'⟩ := he'
  refine ⟨?_, ?_, ?_⟩
  · intro m m' n n' f g
    simp only [comp_toBimoduleFunctor, TensorCat.BimoduleFunctor.comp_obj,
      TensorCat.BimoduleFunctor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [← Functor.map_comp_assoc, hn f g, Functor.map_comp_assoc, hn' _ _]
  · intro a₁ a₂ m n
    have key := hn' (δₗ F.toBimoduleFunctor.toFunctor a₁ m)
      (δₗ G.toBimoduleFunctor.toFunctor a₂ n)
    rw [Functor.map_comp, Category.assoc] at key
    simp only [comp_toBimoduleFunctor, TensorCat.BimoduleFunctor.comp_obj,
      TensorCat.BimoduleFunctor.comp_map, TensorCat.BimoduleFunctor.δₗ_comp, Iso.trans_hom,
      Functor.mapIso_hom, Category.assoc, MonoidalLeftAction.actionHomRight_comp,
      Functor.map_comp, NatTrans.comp_app]
    rw [← δₗ_naturality_right_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      Category.assoc, hl a₁ a₂ m n]
    simp only [Functor.map_comp, Category.assoc]
    rw [hl' a₁ a₂ _ _, reassoc_of% key, NatTrans.naturality_assoc]
  · intro m n b₁ b₂
    have key := hn' (δᵣ F.toBimoduleFunctor.toFunctor m b₁)
      (δᵣ G.toBimoduleFunctor.toFunctor n b₂)
    rw [Functor.map_comp, Category.assoc] at key
    simp only [comp_toBimoduleFunctor, TensorCat.BimoduleFunctor.comp_obj,
      TensorCat.BimoduleFunctor.comp_map, TensorCat.BimoduleFunctor.δᵣ_comp, Iso.trans_hom,
      Functor.mapIso_hom, Category.assoc, MonoidalRightAction.comp_actionHomLeft,
      Functor.map_comp, NatTrans.comp_app]
    rw [← δᵣ_naturality_left_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      Category.assoc, hr m n b₁ b₂]
    simp only [Functor.map_comp, Category.assoc]
    rw [hr' _ _ b₁ b₂, reassoc_of% key, NatTrans.naturality_assoc]

/-- The monoidal product of 2-morphisms is compatible with their composition: if `H` is a
product of `F` and `G` and `H'` is a product of `F'` and `G'`, then `H ≫ H'` is a product of
`F ≫ F'` and `G ≫ G'`. -/
theorem IsProductFunctor.comp {M'' : BimodCatB A₁ B₁} {N'' : BimodCatB A₂ B₂}
    {P'' : BimodCatB A B} {E'' : ExternalProduct M'' N'' TA TB P''} {F : M ⟶ M'} {G : N ⟶ N'}
    {H : P ⟶ P'} {F' : M' ⟶ M''} {G' : N' ⟶ N''} {H' : P' ⟶ P''}
    (h : IsProductFunctor E E' F G H) (h' : IsProductFunctor E' E'' F' G' H') :
    IsProductFunctor E E'' (F ≫ F') (G ≫ G') (H ≫ H') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨_, he.comp he'⟩

/-- Two presentations of 2-morphisms `H` and `H'` as products of the same pair are compared
by an isomorphism of 2-morphisms: a natural isomorphism `H ≅ H'` that commutes with the
lineators of both actions and has the components `H (m ⊠ n) ≅ F m ⊠ G n ≅ H' (m ⊠ n)` at the
objects `m ⊠ n`. -/
theorem IsProductVia.exists_iso {F : M ⟶ M'} {G : N ⟶ N'} {H H' : P ⟶ P'}
    {e : ProductComparison E E' F G H} {e' : ProductComparison E E' F G H'}
    (he : IsProductVia E E' F G H e) (he' : IsProductVia E E' F G H' e') :
    ∃ φ : H ≅ H', ∀ (m : M.carrier) (n : N.carrier),
      φ.hom.1.app ((E.functor.obj m).obj n) = (e m n).hom ≫ (e' m n).inv := by
  obtain ⟨hn, hl, hr⟩ := he
  obtain ⟨hn', hl', hr'⟩ := he'
  have := P'.isLocallyPresentable
  obtain ⟨φ, hφ⟩ := E.isDeligneKellyProduct.exists_iso_app H.isCocontinuousLinear
    H'.isCocontinuousLinear (fun m n => e m n ≪≫ (e' m n).symm) (by
      intro m m' n n' f g
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
      rw [← Category.assoc, hn f g, Category.assoc, Category.assoc]
      congr 1
      rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, Category.assoc]
      exact (hn' f g).symm)
  simp only [Iso.trans_hom, Iso.symm_hom] at hφ
  have hleft := PrTensorLemmas.δₗ_comp_actionHomRight_eq_of_generators
    (T := Functor.curry.obj TA.functor) TA.isDeligneKellyProduct E.isDeligneKellyProduct
    P.leftAction_bilinear P'.leftAction_bilinear H.isCocontinuousLinear H'.isCocontinuousLinear
    φ.hom (by
      intro a₁ a₂ m n
      change δₗ H.toBimoduleFunctor.toFunctor (TA.functor.obj (a₁, a₂))
            ((E.functor.obj m).obj n) ≫
          (TA.functor.obj (a₁, a₂) ⊴ₗ φ.hom.app ((E.functor.obj m).obj n)) =
        φ.hom.app (TA.functor.obj (a₁, a₂) ⊙ₗ (E.functor.obj m).obj n) ≫
          δₗ H'.toBimoduleFunctor.toFunctor (TA.functor.obj (a₁, a₂))
            ((E.functor.obj m).obj n)
      have h₁ := hl a₁ a₂ m n
      have h₂ := hl' a₁ a₂ m n
      have hnat := φ.hom.naturality (E.leftIso a₁ a₂ m n).hom
      rw [← cancel_epi (H.toBimoduleFunctor.toFunctor.map (E.leftIso a₁ a₂ m n).hom),
        ← Category.assoc _ (φ.hom.app _), hnat, hφ, hφ,
        MonoidalLeftAction.actionHomRight_comp]
      rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ (_ ⊴ₗ (e m n).hom), h₁]
      rw [← cancel_mono (TA.functor.obj (a₁, a₂) ⊴ₗ (e' m n).hom)]
      simp only [Category.assoc]
      rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
        MonoidalLeftAction.actionHomRight_id, Category.comp_id, h₂, Iso.inv_hom_id_assoc])
  have hright := PrTensorLemmas.δᵣ_comp_actionHomLeft_eq_of_generators
    (T := Functor.curry.obj TB.functor) TB.isDeligneKellyProduct E.isDeligneKellyProduct
    P.rightAction_bilinear P'.rightAction_bilinear H.isCocontinuousLinear
    H'.isCocontinuousLinear φ.hom (by
      intro m n b₁ b₂
      change δᵣ H.toBimoduleFunctor.toFunctor ((E.functor.obj m).obj n)
            (TB.functor.obj (b₁, b₂)) ≫
          (φ.hom.app ((E.functor.obj m).obj n) ⊵ᵣ TB.functor.obj (b₁, b₂)) =
        φ.hom.app ((E.functor.obj m).obj n ⊙ᵣ TB.functor.obj (b₁, b₂)) ≫
          δᵣ H'.toBimoduleFunctor.toFunctor ((E.functor.obj m).obj n)
            (TB.functor.obj (b₁, b₂))
      have h₁ := hr m n b₁ b₂
      have h₂ := hr' m n b₁ b₂
      have hnat := φ.hom.naturality (E.rightIso m n b₁ b₂).hom
      rw [← cancel_epi (H.toBimoduleFunctor.toFunctor.map (E.rightIso m n b₁ b₂).hom),
        ← Category.assoc _ (φ.hom.app _), hnat, hφ, hφ,
        MonoidalRightAction.comp_actionHomLeft]
      rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ ((e m n).hom ⊵ᵣ _), h₁]
      rw [← cancel_mono ((e' m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂))]
      simp only [Category.assoc]
      rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
        MonoidalRightAction.id_actionHomLeft, Category.comp_id, h₂, Iso.inv_hom_id_assoc])
  let γ : H ⟶ H' := ⟨φ.hom, ⟨hleft, hright⟩⟩
  have hγ := TensorCat.BimoduleFunctor.isIso_of_isIso_val
    (F := H.toBimoduleFunctor) (G := H'.toBimoduleFunctor) γ (inferInstance : IsIso φ.hom)
  obtain ⟨δ, h₁, h₂⟩ := hγ.out
  exact ⟨⟨γ, δ, h₁, h₂⟩, hφ⟩

/-- A product of two 2-morphisms is unique up to isomorphism of 2-morphisms: two 2-morphisms
that are products of the same pair are isomorphic, by a natural isomorphism of the underlying
functors that commutes with the lineators of both actions. -/
theorem IsProductFunctor.nonempty_iso {F : M ⟶ M'} {G : N ⟶ N'} {H H' : P ⟶ P'}
    (h : IsProductFunctor E E' F G H) (h' : IsProductFunctor E E' F G H') :
    Nonempty (H ≅ H') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  obtain ⟨φ, -⟩ := he.exists_iso he'
  exact ⟨φ⟩

/-- Every two bimodule functors `F` and `G` have a product, whatever external products of their
sources and of their targets are taken, and it is unique up to the isomorphism that compares the
two presentations. -/
theorem exists_isProductVia_and_iso (E : ExternalProduct M N TA TB P)
    (E' : ExternalProduct M' N' TA TB P') (F : M ⟶ M') (G : N ⟶ N') :
    ∃ (H : P ⟶ P') (e : ProductComparison E E' F G H), IsProductVia E E' F G H e ∧
      ∀ (H' : P ⟶ P') (e' : ProductComparison E E' F G H'), IsProductVia E E' F G H' e' →
        ∃ φ : H ≅ H', ∀ (m : M.carrier) (n : N.carrier),
          φ.hom.1.app ((E.functor.obj m).obj n) = (e m n).hom ≫ (e' m n).inv := by
  obtain ⟨H, e, he⟩ := exists_isProductVia E E' F G
  exact ⟨H, e, he, fun H' e' he' => he.exists_iso he'⟩

/-- The components of an isomorphism of 2-morphisms, as isomorphisms. -/
def Hom.appIso {C D : TensCat k} {M N : BimodCatB C D} {F G : M ⟶ N} (φ : F ≅ G)
    (m : M.carrier) :
    F.toBimoduleFunctor.toFunctor.obj m ≅ G.toBimoduleFunctor.toFunctor.obj m where
  hom := φ.hom.1.app m
  inv := φ.inv.1.app m
  hom_inv_id := by
    rw [← BimodCatB.Hom.comp_val_app, φ.hom_inv_id, BimodCatB.Hom.id_val_app]
  inv_hom_id := by
    rw [← BimodCatB.Hom.comp_val_app, φ.inv_hom_id, BimodCatB.Hom.id_val_app]

/-- Isomorphisms that present `H` as a product of `F` and `G`, composed with the components
of an isomorphism `H' ≅ H` of 2-morphisms, present `H'` as a product of `F` and `G`. -/
theorem IsProductVia.appIso_trans {F : M ⟶ M'} {G : N ⟶ N'} {H H' : P ⟶ P'}
    {e : ProductComparison E E' F G H}
    (he : IsProductVia E E' F G H e) (φ : H' ≅ H) :
    IsProductVia E E' F G H' fun m n => Hom.appIso φ ((E.functor.obj m).obj n) ≪≫ e m n := by
  obtain ⟨hn, hl, hr⟩ := he
  refine ⟨?_, ?_, ?_⟩
  · intro m m' n n' f g
    simp only [Iso.trans_hom, Hom.appIso]
    rw [← Category.assoc, φ.hom.1.naturality, Category.assoc, hn f g, Category.assoc]
  · intro a₁ a₂ m n
    simp only [Iso.trans_hom, Hom.appIso]
    have h₁ := φ.hom.2.1 (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n)
    rw [MonoidalLeftAction.actionHomRight_comp, ← Category.assoc
      (δₗ H'.toBimoduleFunctor.toFunctor _ _), h₁, Category.assoc, ← Category.assoc,
      φ.hom.1.naturality, Category.assoc, hl a₁ a₂ m n, Category.assoc]
  · intro m n b₁ b₂
    simp only [Iso.trans_hom, Hom.appIso]
    have h₁ := φ.hom.2.2 ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂))
    rw [MonoidalRightAction.comp_actionHomLeft, ← Category.assoc
      (δᵣ H'.toBimoduleFunctor.toFunctor _ _), h₁, Category.assoc, ← Category.assoc,
      φ.hom.1.naturality, Category.assoc, hr m n b₁ b₂, Category.assoc]

/-- A 2-morphism isomorphic to a product of two 2-morphisms is a product of them. -/
theorem IsProductFunctor.of_iso {F : M ⟶ M'} {G : N ⟶ N'} {H H' : P ⟶ P'}
    (h : IsProductFunctor E E' F G H) (φ : H' ≅ H) : IsProductFunctor E E' F G H' := by
  obtain ⟨e, he⟩ := h
  exact ⟨_, he.appIso_trans φ⟩

/-- Value: if tensoring on the right with `x` is a product of tensoring on the right with `v`
and tensoring on the right with `w`, for the products of identity bimodule categories given
by a presentation `T` of `A` as `A₁ ⊠ A₂`, then `x` is isomorphic to `v ⊠ w`. -/
theorem IsProductFunctor.nonempty_iso_of_tensorRightHom {A₁ A₂ A : BrTensCat k}
    (T : TensCat.Product A₁.toTensCat A₂.toTensCat A.toTensCat) {v : A₁.carrier}
    {w : A₂.carrier} {x : A.carrier}
    (h : IsProductFunctor (ExternalProduct.ofProduct T) (ExternalProduct.ofProduct T)
      (BimodCatB.tensorRightHom A₁ v) (BimodCatB.tensorRightHom A₂ w)
      (BimodCatB.tensorRightHom A x)) :
    Nonempty (x ≅ T.functor.obj (v, w)) := by
  obtain ⟨e, -⟩ := h
  have i₁ : 𝟙_ A₁.carrier ⊗ v ≅ v := λ_ v
  have i₂ : 𝟙_ A₂.carrier ⊗ w ≅ w := λ_ w
  exact ⟨(λ_ x).symm ≪≫ whiskerRightIso (Functor.Monoidal.εIso T.functor) x ≪≫
    e (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) ≪≫ T.functor.mapIso (Iso.prod i₁ i₂)⟩

/-- Non-example: on vector spaces, tensoring with the plane `k × k` is not a product of
tensoring with the line and tensoring with the line, however the category of vector spaces is
presented as a product of itself with itself. -/
theorem not_isProductFunctor_tensorRightHom_plane
    (T : TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat
      (BrTensCat.vect k).toTensCat) :
    ¬ IsProductFunctor (ExternalProduct.ofProduct T) (ExternalProduct.ofProduct T)
      (BimodCatB.tensorRightHom (BrTensCat.vect k) (𝟙_ (ModuleCat.{u} k)))
      (BimodCatB.tensorRightHom (BrTensCat.vect k) (𝟙_ (ModuleCat.{u} k)))
      (BimodCatB.tensorRightHom (BrTensCat.vect k) (ModuleCat.of k (k × k))) := by
  intro h
  obtain ⟨i⟩ := IsProductFunctor.nonempty_iso_of_tensorRightHom T h
  have j : ModuleCat.of k (k × k) ≅ ModuleCat.of k k :=
    i ≪≫ (Functor.Monoidal.εIso T.functor).symm
  have h₁ := j.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at h₁
  have h₂ : Module.finrank k (ModuleCat.of k k) = 1 := Module.finrank_self k
  have h₃ : Module.finrank k k = 1 := Module.finrank_self k
  omega

/-- The presentation of the tensor category underlying `A` as a product of those underlying
`A₁` and `A₂` that is given by a presentation of `A` as a product of the braided tensor
categories `A₁` and `A₂`: the same functor. -/
def _root_.PrTensor.BrTensCat.Product.toTensCatProduct {A₁ A₂ A : BrTensCat k}
    (T : BrTensCat.Product A₁ A₂ A) :
    TensCat.Product A₁.toTensCat A₂.toTensCat A.toTensCat where
  functor := T.functor
  monoidal := T.monoidal
  isDeligneKellyProduct := T.isDeligneKellyProduct

/-- For a presentation `T` of the braided tensor category `A` as the product of the braided
tensor categories `A₁` and `A₂`, the tensorator of `T` presents tensoring on the right with
`v ⊠ w` as a product of tensoring on the right with `v` and tensoring on the right with `w`.
The compatibility with the left lineators, which are associators, is the associativity of
the tensorator, and the compatibility with the right lineators, which move the acting object
past `v`, `w` and `v ⊠ w` by the braidings, holds because `T` carries the pairs of braidings
to the braiding. -/
theorem isProductVia_tensorRightHom {A₁ A₂ A : BrTensCat k}
    (T : BrTensCat.Product A₁ A₂ A) (v : A₁.carrier) (w : A₂.carrier) :
    IsProductVia (ExternalProduct.ofProduct T.toTensCatProduct)
      (ExternalProduct.ofProduct T.toTensCatProduct)
      (BimodCatB.tensorRightHom A₁ v) (BimodCatB.tensorRightHom A₂ w)
      (BimodCatB.tensorRightHom A (T.functor.obj (v, w)))
      fun m n => Functor.Monoidal.μIso T.functor (m, n) (v, w) := by
  have key : ∀ {m m' : A₁.carrier} {n n' : A₂.carrier} (f : m ⟶ m') (g : n ⟶ n'),
      (T.functor.map (Prod.mkHom f (𝟙 n)) ≫ T.functor.map (Prod.mkHom (𝟙 m') g)) ▷
          T.functor.obj (v, w) ≫ μ T.functor (m', n') (v, w) =
        μ T.functor (m, n) (v, w) ≫ T.functor.map (Prod.mkHom (f ▷ v) (𝟙 (n ⊗ w))) ≫
          T.functor.map (Prod.mkHom (𝟙 (m' ⊗ v)) (g ▷ w)) := by
    intro m m' n n' f g
    rw [TensorCat.map_mkHom_comp T.functor f g,
      TensorCat.map_mkHom_comp T.functor (f ▷ v) (g ▷ w)]
    exact μ_natural_left T.functor (Prod.mkHom f g :
      ((m, n) : A₁.carrier × A₂.carrier) ⟶ (m', n')) (v, w)
  refine ⟨?_, ?_, ?_⟩
  · intro m m' n n' f g
    exact key f g
  · intro a₁ a₂ m n
    exact TensorCat.curry_μ_associativity T.functor a₁ m v a₂ n w
  · intro m n b₁ b₂
    exact TensorCat.curry_μ_braiding T.functor T.isProdBraided m b₁ v n b₂ w

/-- Example: for a presentation `T` of the braided tensor category `A` as the product of the
braided tensor categories `A₁` and `A₂`, tensoring on the right with `v ⊠ w` is a product of
tensoring on the right with `v` and tensoring on the right with `w`. -/
theorem isProductFunctor_tensorRightHom {A₁ A₂ A : BrTensCat k}
    (T : BrTensCat.Product A₁ A₂ A) (v : A₁.carrier) (w : A₂.carrier) :
    IsProductFunctor (ExternalProduct.ofProduct T.toTensCatProduct)
      (ExternalProduct.ofProduct T.toTensCatProduct)
      (BimodCatB.tensorRightHom A₁ v) (BimodCatB.tensorRightHom A₂ w)
      (BimodCatB.tensorRightHom A (T.functor.obj (v, w))) :=
  ⟨_, isProductVia_tensorRightHom T v w⟩

/-- Such products exist for every braided tensor category `A`: there is a presentation `T`
of `A` as a product of the vector spaces with `A`, and then tensoring on the right with
`V ⊠ x` is a product of tensoring on the right with the vector space `V` and tensoring on the
right with the object `x` of `A`, for all `V` and `x`. -/
theorem exists_isProductFunctor_tensorRightHom_vect (A : BrTensCat k) :
    ∃ T : BrTensCat.Product (BrTensCat.vect k) A A,
      ∀ (V : ModuleCat.{u} k) (x : A.carrier),
        IsProductFunctor (ExternalProduct.ofProduct T.toTensCatProduct)
          (ExternalProduct.ofProduct T.toTensCatProduct)
          (BimodCatB.tensorRightHom (BrTensCat.vect k) V) (BimodCatB.tensorRightHom A x)
          (BimodCatB.tensorRightHom A (T.functor.obj (V, x))) := by
  obtain ⟨T⟩ := BrTensCat.nonempty_product_vect A
  exact ⟨T, fun V x => isProductFunctor_tensorRightHom T V x⟩

/-- An isomorphism `x ≅ x'` of a braided tensor category gives an isomorphism between the
2-morphisms that tensor on the right with `x` and with `x'`. -/
noncomputable def tensorRightHomIso {A : BrTensCat k} {x x' : A.carrier} (i : x ≅ x') :
    BimodCatB.tensorRightHom A x ≅ BimodCatB.tensorRightHom A x' where
  hom := BimodCatB.tensorRightHomMap i.hom
  inv := BimodCatB.tensorRightHomMap i.inv
  hom_inv_id := by
    rw [← (BimodCatB.tensorRightHomMap_app A i.hom i.inv (𝟙_ _)).2.2, i.hom_inv_id]
    exact (BimodCatB.tensorRightHomMap_app A i.hom i.inv (𝟙_ _)).2.1
  inv_hom_id := by
    rw [← (BimodCatB.tensorRightHomMap_app A i.inv i.hom (𝟙_ _)).2.2, i.inv_hom_id]
    exact (BimodCatB.tensorRightHomMap_app A i.inv i.hom (𝟙_ _)).2.1

/-- Value: for a presentation `T` of `A` as a product of the braided tensor categories `A₁`
and `A₂`, tensoring on the right with `x` is a product of tensoring on the right with `v`
and tensoring on the right with `w` exactly when `x` is isomorphic to `v ⊠ w`. -/
theorem isProductFunctor_tensorRightHom_iff {A₁ A₂ A : BrTensCat k}
    (T : BrTensCat.Product A₁ A₂ A) (v : A₁.carrier) (w : A₂.carrier) (x : A.carrier) :
    IsProductFunctor (ExternalProduct.ofProduct T.toTensCatProduct)
        (ExternalProduct.ofProduct T.toTensCatProduct)
        (BimodCatB.tensorRightHom A₁ v) (BimodCatB.tensorRightHom A₂ w)
        (BimodCatB.tensorRightHom A x) ↔
      Nonempty (x ≅ T.functor.obj (v, w)) := by
  constructor
  · intro h
    exact IsProductFunctor.nonempty_iso_of_tensorRightHom T.toTensCatProduct h
  · rintro ⟨i⟩
    exact (isProductFunctor_tensorRightHom T v w).of_iso (tensorRightHomIso i)

/-- The isomorphisms through which a 3-morphism is a product present its source and its
target as products of the sources and of the targets. -/
theorem IsProductTransformation.isProductFunctor {F F' : M ⟶ M'} {G G' : N ⟶ N'}
    {H H' : P ⟶ P'} {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}
    {e : ProductComparison E E' F G H} {e' : ProductComparison E E' F' G' H'}
    (h : IsProductTransformation E E' e e' α β γ) :
    IsProductFunctor E E' F G H ∧ IsProductFunctor E E' F' G' H' :=
  ⟨⟨e, h.1⟩, ⟨e', h.2.1⟩⟩

/-- The identity 3-morphism of a 2-morphism `H` is the product of the identity 3-morphisms of
`F` and `G`, through any presentation of `H` as a product of `F` and `G`, taken for the
source and for the target. -/
theorem isProductTransformation_id {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'}
    {e : ProductComparison E E' F G H} (he : IsProductVia E E' F G H e) :
    IsProductTransformation E E' e e (𝟙 F) (𝟙 G) (𝟙 H) := by
  refine ⟨he, he, fun m n => ?_⟩
  rw [BimodCatB.Hom.id_val_app, BimodCatB.Hom.id_val_app, BimodCatB.Hom.id_val_app]
  simp

/-- Products of 3-morphisms compose: the composite of the product of `α` and `β` with the
product of `α'` and `β'` is the product of `α ≫ α'` and `β ≫ β'`, through the presentations
of the first source and of the last target. -/
theorem IsProductTransformation.comp {F F' F'' : M ⟶ M'} {G G' G'' : N ⟶ N'}
    {H H' H'' : P ⟶ P'} {α : F ⟶ F'} {α' : F' ⟶ F''} {β : G ⟶ G'} {β' : G' ⟶ G''}
    {γ : H ⟶ H'} {γ' : H' ⟶ H''} {e : ProductComparison E E' F G H}
    {e' : ProductComparison E E' F' G' H'} {e'' : ProductComparison E E' F'' G'' H''}
    (h : IsProductTransformation E E' e e' α β γ)
    (h' : IsProductTransformation E E' e' e'' α' β' γ') :
    IsProductTransformation E E' e e'' (α ≫ α') (β ≫ β') (γ ≫ γ') := by
  refine ⟨h.1, h'.2.1, fun m n => ?_⟩
  rw [BimodCatB.Hom.comp_val_app, BimodCatB.Hom.comp_val_app, BimodCatB.Hom.comp_val_app,
    Category.assoc, h'.2.2 m n, ← Category.assoc, h.2.2 m n, Category.assoc]
  congr 1
  exact TensorCat.curry_map_comp E'.functor (α.1.app m) (α'.1.app m) (β.1.app n) (β'.1.app n)

/-- A product of two invertible 3-morphisms is invertible. -/
theorem IsProductTransformation.isIso {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : P ⟶ P'}
    {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'} {e : ProductComparison E E' F G H}
    {e' : ProductComparison E E' F' G' H'} (h : IsProductTransformation E E' e e' α β γ)
    (hα : IsIso α) (hβ : IsIso β) : IsIso γ := by
  obtain ⟨-, -, hγ⟩ := h
  have := P'.isLocallyPresentable
  suffices hval : IsIso γ.1 by
    have hγ' := TensorCat.BimoduleFunctor.isIso_of_isIso_val
      (F := H.toBimoduleFunctor) (G := H'.toBimoduleFunctor) γ hval
    obtain ⟨δ, h₁, h₂⟩ := hγ'.out
    exact ⟨⟨δ, h₁, h₂⟩⟩
  refine E.isDeligneKellyProduct.isIso_of_isIso_app H.isCocontinuousLinear
    H'.isCocontinuousLinear γ.1 ?_
  intro m n
  have h1 : IsIso (α.1.app m) := BimodCatB.isIso_app_of_iso (asIso α) m
  have h2 : IsIso (β.1.app n) := BimodCatB.isIso_app_of_iso (asIso β) n
  have h3 : γ.1.app ((E.functor.obj m).obj n) =
      (e m n).hom ≫ ((E'.functor.map (α.1.app m)).app (G.toBimoduleFunctor.toFunctor.obj n) ≫
        (E'.functor.obj (F'.toBimoduleFunctor.toFunctor.obj m)).map (β.1.app n)) ≫
          (e' m n).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, hγ m n]
  rw [h3]
  infer_instance

/-- Through given presentations of the source and of the target as products, two
3-morphisms have at most one product. -/
theorem IsProductTransformation.unique {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : P ⟶ P'}
    {α : F ⟶ F'} {β : G ⟶ G'} {γ γ' : H ⟶ H'} {e : ProductComparison E E' F G H}
    {e' : ProductComparison E E' F' G' H'} (h : IsProductTransformation E E' e e' α β γ)
    (h' : IsProductTransformation E E' e e' α β γ') : γ = γ' := by
  have := P'.isLocallyPresentable
  refine Subtype.ext (E.isDeligneKellyProduct.natTrans_ext H.isCocontinuousLinear
    H'.isCocontinuousLinear fun m n => ?_)
  rw [← cancel_mono (e' m n).hom, h.2.2 m n, h'.2.2 m n]

/-- Through presentations `e` of `H` as a product of `F` and `G` and `e'` of `H'` as a
product of `F'` and `G'`, every two 3-morphisms `α : F ⟶ F'` and `β : G ⟶ G'` have a product
`H ⟶ H'`. The natural transformation with the components `α m ⊠ β n` at the objects `m ⊠ n`
exists by the universal property of the Deligne–Kelly product; it commutes with the
lineators of both actions because it does so at the objects `(a₁ ⊠ a₂) ⊙ (m ⊠ n)`, where
`α` and `β` commute with the lineators. -/
theorem IsProductVia.exists_isProductTransformation {F F' : M ⟶ M'} {G G' : N ⟶ N'}
    {H H' : P ⟶ P'} {e : ProductComparison E E' F G H}
    {e' : ProductComparison E E' F' G' H'} (he : IsProductVia E E' F G H e)
    (he' : IsProductVia E E' F' G' H' e') (α : F ⟶ F') (β : G ⟶ G') :
    ∃ γ : H ⟶ H', IsProductTransformation E E' e e' α β γ := by
  obtain ⟨hn, hl, hr⟩ := he
  obtain ⟨hn', hl', hr'⟩ := he'
  have := P'.isLocallyPresentable
  obtain ⟨γ₀, hγ₀⟩ := E.isDeligneKellyProduct.exists_natTrans_app H.isCocontinuousLinear
    H'.isCocontinuousLinear
    (fun m n => (e m n).hom ≫
      ((E'.functor.map (α.1.app m)).app (G.toBimoduleFunctor.toFunctor.obj n) ≫
        (E'.functor.obj (F'.toBimoduleFunctor.toFunctor.obj m)).map (β.1.app n)) ≫
          (e' m n).inv) (by
      intro m m' n n' f g
      have h₁ := hn f g
      have h₂ : (e' m n).inv ≫ H'.toBimoduleFunctor.toFunctor.map
            ((E.functor.map f).app n ≫ (E.functor.obj m').map g) =
          ((E'.functor.map (F'.toBimoduleFunctor.toFunctor.map f)).app
              (G'.toBimoduleFunctor.toFunctor.obj n) ≫
            (E'.functor.obj (F'.toBimoduleFunctor.toFunctor.obj m')).map
              (G'.toBimoduleFunctor.toFunctor.map g)) ≫ (e' m' n').inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact hn' f g
      have h₃ := TensorCat.curry_map_square E'.functor (α.1.naturality f) (β.1.naturality g)
      simp only [Category.assoc]
      rw [h₂, reassoc_of% h₁]
      congr 1
      simp only [← Category.assoc]
      congr 1
      simp only [Category.assoc]
      simp only [Category.assoc] at h₃
      exact h₃)
  have hleft := PrTensorLemmas.δₗ_comp_actionHomRight_eq_of_generators
    (T := Functor.curry.obj TA.functor) TA.isDeligneKellyProduct E.isDeligneKellyProduct
    P.leftAction_bilinear P'.leftAction_bilinear H.isCocontinuousLinear H'.isCocontinuousLinear
    γ₀ (by
      intro a₁ a₂ m n
      change δₗ H.toBimoduleFunctor.toFunctor (TA.functor.obj (a₁, a₂))
            ((E.functor.obj m).obj n) ≫
          (TA.functor.obj (a₁, a₂) ⊴ₗ γ₀.app ((E.functor.obj m).obj n)) =
        γ₀.app (TA.functor.obj (a₁, a₂) ⊙ₗ (E.functor.obj m).obj n) ≫
          δₗ H'.toBimoduleFunctor.toFunctor (TA.functor.obj (a₁, a₂))
            ((E.functor.obj m).obj n)
      have h₁ := hl a₁ a₂ m n
      have h₂ := hl' a₁ a₂ m n
      have hnat := γ₀.naturality (E.leftIso a₁ a₂ m n).hom
      have hsq := TensorCat.curry_map_square E'.functor (α.2.1 a₁ m) (β.2.1 a₂ n)
      have hL : (E'.functor.map (a₁ ⊴ₗ α.1.app m)).app
            (a₂ ⊙ₗ G.toBimoduleFunctor.toFunctor.obj n) ≫
          (E'.functor.obj (a₁ ⊙ₗ F'.toBimoduleFunctor.toFunctor.obj m)).map (a₂ ⊴ₗ β.1.app n) ≫
            (E'.leftIso a₁ a₂ (F'.toBimoduleFunctor.toFunctor.obj m)
              (G'.toBimoduleFunctor.toFunctor.obj n)).hom =
          (E'.leftIso a₁ a₂ (F.toBimoduleFunctor.toFunctor.obj m)
              (G.toBimoduleFunctor.toFunctor.obj n)).hom ≫
            (TA.functor.obj (a₁, a₂) ⊴ₗ
              ((E'.functor.map (α.1.app m)).app (G.toBimoduleFunctor.toFunctor.obj n) ≫
                (E'.functor.obj (F'.toBimoduleFunctor.toFunctor.obj m)).map (β.1.app n))) := by
        have h0 := E'.leftIso_naturality (𝟙 a₁) (𝟙 a₂) (α.1.app m) (β.1.app n)
        have h00 : TA.functor.map (Prod.mkHom (𝟙 a₁) (𝟙 a₂)) = 𝟙 (TA.functor.obj (a₁, a₂)) :=
          TA.functor.map_id (a₁, a₂)
        rw [h00, MonoidalLeftAction.id_actionHom, MonoidalLeftAction.id_actionHom,
          MonoidalLeftAction.id_actionHom] at h0
        exact h0
      simp only [Category.assoc] at hsq
      rw [← cancel_epi (H.toBimoduleFunctor.toFunctor.map (E.leftIso a₁ a₂ m n).hom),
        ← Category.assoc _ (γ₀.app _), hnat, hγ₀, hγ₀,
        MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_comp]
      rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ (_ ⊴ₗ (e m n).hom), h₁]
      rw [← cancel_mono (TA.functor.obj (a₁, a₂) ⊴ₗ (e' m n).hom)]
      simp only [Category.assoc]
      rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
        MonoidalLeftAction.actionHomRight_id, Category.comp_id, h₂, Iso.inv_hom_id_assoc]
      rw [← hL, reassoc_of% hsq])
  have hright := PrTensorLemmas.δᵣ_comp_actionHomLeft_eq_of_generators
    (T := Functor.curry.obj TB.functor) TB.isDeligneKellyProduct E.isDeligneKellyProduct
    P.rightAction_bilinear P'.rightAction_bilinear H.isCocontinuousLinear
    H'.isCocontinuousLinear γ₀ (by
      intro m n b₁ b₂
      change δᵣ H.toBimoduleFunctor.toFunctor ((E.functor.obj m).obj n)
            (TB.functor.obj (b₁, b₂)) ≫
          (γ₀.app ((E.functor.obj m).obj n) ⊵ᵣ TB.functor.obj (b₁, b₂)) =
        γ₀.app ((E.functor.obj m).obj n ⊙ᵣ TB.functor.obj (b₁, b₂)) ≫
          δᵣ H'.toBimoduleFunctor.toFunctor ((E.functor.obj m).obj n)
            (TB.functor.obj (b₁, b₂))
      have h₁ := hr m n b₁ b₂
      have h₂ := hr' m n b₁ b₂
      have hnat := γ₀.naturality (E.rightIso m n b₁ b₂).hom
      have hsq := TensorCat.curry_map_square E'.functor (α.2.2 m b₁) (β.2.2 n b₂)
      have hR : (E'.functor.map (α.1.app m ⊵ᵣ b₁)).app
            (G.toBimoduleFunctor.toFunctor.obj n ⊙ᵣ b₂) ≫
          (E'.functor.obj (F'.toBimoduleFunctor.toFunctor.obj m ⊙ᵣ b₁)).map (β.1.app n ⊵ᵣ b₂) ≫
            (E'.rightIso (F'.toBimoduleFunctor.toFunctor.obj m)
              (G'.toBimoduleFunctor.toFunctor.obj n) b₁ b₂).hom =
          (E'.rightIso (F.toBimoduleFunctor.toFunctor.obj m)
              (G.toBimoduleFunctor.toFunctor.obj n) b₁ b₂).hom ≫
            (((E'.functor.map (α.1.app m)).app (G.toBimoduleFunctor.toFunctor.obj n) ≫
                (E'.functor.obj (F'.toBimoduleFunctor.toFunctor.obj m)).map (β.1.app n)) ⊵ᵣ
              TB.functor.obj (b₁, b₂)) := by
        have h0 := E'.rightIso_naturality (α.1.app m) (β.1.app n) (𝟙 b₁) (𝟙 b₂)
        have h00 : TB.functor.map (Prod.mkHom (𝟙 b₁) (𝟙 b₂)) = 𝟙 (TB.functor.obj (b₁, b₂)) :=
          TB.functor.map_id (b₁, b₂)
        rw [h00, MonoidalRightAction.actionHom_id, MonoidalRightAction.actionHom_id,
          MonoidalRightAction.actionHom_id] at h0
        exact h0
      simp only [Category.assoc] at hsq
      rw [← cancel_epi (H.toBimoduleFunctor.toFunctor.map (E.rightIso m n b₁ b₂).hom),
        ← Category.assoc _ (γ₀.app _), hnat, hγ₀, hγ₀,
        MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.comp_actionHomLeft]
      rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ ((e m n).hom ⊵ᵣ _), h₁]
      rw [← cancel_mono ((e' m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂))]
      simp only [Category.assoc]
      rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
        MonoidalRightAction.id_actionHomLeft, Category.comp_id, h₂, Iso.inv_hom_id_assoc]
      rw [← hR, reassoc_of% hsq])
  refine ⟨⟨γ₀, ⟨hleft, hright⟩⟩, ⟨hn, hl, hr⟩, ⟨hn', hl', hr'⟩, fun m n => ?_⟩
  change γ₀.app ((E.functor.obj m).obj n) ≫ (e' m n).hom = _
  rw [hγ₀ m n]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Through given presentations of the source and of the target as products, two
3-morphisms have exactly one product. -/
theorem IsProductVia.existsUnique_isProductTransformation {F F' : M ⟶ M'} {G G' : N ⟶ N'}
    {H H' : P ⟶ P'} {e : ProductComparison E E' F G H}
    {e' : ProductComparison E E' F' G' H'} (he : IsProductVia E E' F G H e)
    (he' : IsProductVia E E' F' G' H' e') (α : F ⟶ F') (β : G ⟶ G') :
    ∃! γ : H ⟶ H', IsProductTransformation E E' e e' α β γ := by
  obtain ⟨γ, hγ⟩ := he.exists_isProductTransformation he' α β
  exact ⟨γ, hγ, fun γ' hγ' => hγ'.unique hγ⟩

/-- Example: for a presentation `T` of `A` as a product of the braided tensor categories
`A₁` and `A₂`, the 3-morphism of `f ⊠ g` between the 2-morphisms that tensor on the right
with `v ⊠ w` and with `v' ⊠ w'` is the product of the 3-morphisms of `f : v ⟶ v'` and of
`g : w ⟶ w'`, through the tensorator of `T`. -/
theorem isProductTransformation_tensorRightHomMap {A₁ A₂ A : BrTensCat k}
    (T : BrTensCat.Product A₁ A₂ A) {v v' : A₁.carrier} {w w' : A₂.carrier} (f : v ⟶ v')
    (g : w ⟶ w') :
    IsProductTransformation (ExternalProduct.ofProduct T.toTensCatProduct)
      (ExternalProduct.ofProduct T.toTensCatProduct)
      (fun m n => Functor.Monoidal.μIso T.functor (m, n) (v, w))
      (fun m n => Functor.Monoidal.μIso T.functor (m, n) (v', w'))
      (BimodCatB.tensorRightHomMap f) (BimodCatB.tensorRightHomMap g)
      (BimodCatB.tensorRightHomMap (T.functor.map (Prod.mkHom f g :
        ((v, w) : A₁.carrier × A₂.carrier) ⟶ (v', w')))) := by
  have key : ∀ (m : A₁.carrier) (n : A₂.carrier),
      T.functor.obj (m, n) ◁ T.functor.map (Prod.mkHom f g :
          ((v, w) : A₁.carrier × A₂.carrier) ⟶ (v', w')) ≫ μ T.functor (m, n) (v', w') =
        μ T.functor (m, n) (v, w) ≫ T.functor.map (Prod.mkHom (m ◁ f) (𝟙 (n ⊗ w))) ≫
          T.functor.map (Prod.mkHom (𝟙 (m ⊗ v')) (n ◁ g)) := by
    intro m n
    rw [TensorCat.map_mkHom_comp T.functor (m ◁ f) (n ◁ g)]
    exact μ_natural_right T.functor (m, n) (Prod.mkHom f g :
      ((v, w) : A₁.carrier × A₂.carrier) ⟶ (v', w'))
  exact ⟨isProductVia_tensorRightHom T v w, isProductVia_tensorRightHom T v' w',
    fun m n => key m n⟩

/-- Value: the product of the scalar 3-endomorphisms `a` and `b` of the identity 2-morphisms
of two 1-morphisms, through the identity presentations, is the scalar 3-endomorphism `a * b`
of the identity 2-morphism of their product. -/
theorem isProductTransformation_scalar (E : ExternalProduct M N TA TB P) (a b : k) :
    IsProductTransformation E E (fun _ _ => Iso.refl _) (fun _ _ => Iso.refl _)
      (BimodCatB.scalar M a) (BimodCatB.scalar N b) (BimodCatB.scalar P (a * b)) := by
  refine ⟨isProductVia_id E, isProductVia_id E, fun m n => ?_⟩
  have e₁ : (E.functor.map (a • 𝟙 m)).app n = a • 𝟙 ((E.functor.obj m).obj n) := by
    have := (E.isDeligneKellyProduct.isCocontinuousBilinear.2 n).2.1
    have := (E.functor.flip.obj n).map_smul a (𝟙 m)
    simpa using this
  have e₂ : (E.functor.obj m).map (b • 𝟙 n) = b • 𝟙 ((E.functor.obj m).obj n) := by
    have := (E.isDeligneKellyProduct.isCocontinuousBilinear.1 m).2.1
    simp
  rw [BimodCatB.scalar_app, BimodCatB.scalar_app, BimodCatB.scalar_app]
  change ((a * b) • 𝟙 ((E.functor.obj m).obj n)) ≫ 𝟙 _ =
    𝟙 _ ≫ (E.functor.map (a • 𝟙 m)).app n ≫ (E.functor.obj m).map (b • 𝟙 n)
  rw [e₁, e₂, Category.comp_id, Category.id_comp, Linear.comp_smul, Category.comp_id, smul_smul,
    mul_comm]

/-- Value: through the identity presentations, the scalar `c` is the product of the scalars
`a` and `b` exactly when `c = a * b`, as soon as the product `P` of the two 1-morphisms has an
object that is not zero. -/
theorem isProductTransformation_scalar_iff (E : ExternalProduct M N TA TB P) (a b c : k)
    {p : P.carrier} (hp : ¬ IsZero p) :
    IsProductTransformation E E (fun _ _ => Iso.refl _) (fun _ _ => Iso.refl _)
        (BimodCatB.scalar M a) (BimodCatB.scalar N b) (BimodCatB.scalar P c) ↔ c = a * b := by
  constructor
  · intro h
    have h₁ := congrArg (fun t : 𝟙 P ⟶ 𝟙 P => t.1.app p)
      (h.unique (isProductTransformation_scalar E a b))
    simp only [BimodCatB.scalar_app] at h₁
    by_contra hc
    have h₂ : (c - a * b) • 𝟙 p = 0 := by rw [sub_smul, h₁, sub_self]
    have h₃ : 𝟙 p = 0 := by
      have := congrArg (fun t => (c - a * b)⁻¹ • t) h₂
      simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hc)] using this
    exact hp ((IsZero.iff_id_eq_zero p).2 h₃)
  · rintro rfl
    exact isProductTransformation_scalar E a b

/-- The zero 3-endomorphism of the identity 2-morphism of a product `P` of two 1-morphisms is
not a product of their identity 3-morphisms, through whatever presentations, unless every
object of `P` is zero: a product of identity 3-morphisms is invertible. -/
theorem not_isProductTransformation_scalar_zero (E : ExternalProduct M N TA TB P)
    {p : P.carrier} (hp : ¬ IsZero p) (e e' : ProductComparison E E (𝟙 M) (𝟙 N) (𝟙 P)) :
    ¬ IsProductTransformation E E e e' (𝟙 (𝟙 M)) (𝟙 (𝟙 N)) (BimodCatB.scalar P 0) := by
  intro h
  have hγ := h.isIso inferInstance inferInstance
  have h0 : IsIso ((BimodCatB.scalar P 0).1.app p) :=
    BimodCatB.isIso_app_of_iso (asIso (BimodCatB.scalar P 0)) p
  rw [BimodCatB.scalar_app, zero_smul] at h0
  have h1 : IsIso (0 : p ⟶ p) := h0
  exact hp ((IsZero.iff_id_eq_zero p).2 (by
    rw [← IsIso.hom_inv_id (0 : p ⟶ p), zero_comp]))

open Classical in
/-- Non-example: on vector spaces over a field in which `2 ≠ 0`, however they are presented as a
product of two copies of themselves, the scalars `0` have no product through the isomorphisms
that are minus the identity of `m ⊠ n` when `m` is one-dimensional and the identity otherwise,
taken for the source or for the target: every square of zeros commutes, but these isomorphisms
are not natural. -/
theorem not_isProductTransformation_neg_line [NeZero (2 : k)]
    {T T' : TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat
      (BrTensCat.vect k).toTensCat}
    {P : BimodCatB (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat}
    (E : ExternalProduct (BimodCatB.regular (BrTensCat.vect k).toTensCat)
      (BimodCatB.regular (BrTensCat.vect k).toTensCat) T T' P)
    (e : ProductComparison E E (𝟙 _) (𝟙 _) (𝟙 P)) :
    (¬ IsProductTransformation E E (F := 𝟙 _) (G := 𝟙 _) (H := 𝟙 P) (fun m _ =>
        if Nonempty (m ≅ 𝟙_ (ModuleCat.{u} k)) then -Iso.refl _ else Iso.refl _) e
        (BimodCatB.scalar _ 0) (BimodCatB.scalar _ 0) (BimodCatB.scalar P 0)) ∧
      ¬ IsProductTransformation E E (F' := 𝟙 _) (G' := 𝟙 _) (H' := 𝟙 P) e (fun m _ =>
        if Nonempty (m ≅ 𝟙_ (ModuleCat.{u} k)) then -Iso.refl _ else Iso.refl _)
        (BimodCatB.scalar _ 0) (BimodCatB.scalar _ 0) (BimodCatB.scalar P 0) := by
  let c : ProductComparison E E (𝟙 _) (𝟙 _) (𝟙 P) := fun m _ =>
    if Nonempty (m ≅ 𝟙_ (ModuleCat.{u} k)) then -Iso.refl _ else Iso.refl _
  suffices h : ¬ IsProductVia E E (𝟙 _) (𝟙 _) (𝟙 P) c from ⟨fun h₁ => h h₁.1, fun h₂ => h h₂.2.1⟩
  obtain ⟨l, m, f, g, hfg, hl, hm, hz⟩ :
      ∃ (l m : (BimodCatB.regular (BrTensCat.vect k).toTensCat).carrier) (f : l ⟶ m) (g : m ⟶ l),
        f ≫ g = 𝟙 l ∧ Nonempty (l ≅ 𝟙_ (ModuleCat.{u} k)) ∧
          ¬ Nonempty (m ≅ 𝟙_ (ModuleCat.{u} k)) ∧ ¬ IsZero ((E.functor.obj l).obj l) := by
    refine ⟨𝟙_ (ModuleCat.{u} k), ModuleCat.of k (k × k), ModuleCat.ofHom (LinearMap.inl k k k),
      ModuleCat.ofHom (LinearMap.fst k k k), ?_, ⟨Iso.refl _⟩, ?_, E.not_isZero_unit_vect⟩
    · exact congrArg ModuleCat.ofHom (LinearMap.fst_comp_inl k k k)
    · rintro ⟨i⟩
      have h : Module.finrank k (k × k) = Module.finrank k k :=
        (show ModuleCat.of k (k × k) ≅ 𝟙_ (ModuleCat.{u} k) from i).toLinearEquiv.finrank_eq
      rw [Module.finrank_prod, Module.finrank_self] at h
      exact absurd h (by norm_num)
  intro h
  have h₁ := h.1 f (𝟙 l)
  rw [show c l l = -Iso.refl _ from if_pos hl, show c m l = Iso.refl _ from if_neg hm] at h₁
  replace h₁ : ((E.functor.map f).app l ≫ (E.functor.obj m).map (𝟙 l)) ≫ 𝟙 _ =
    (-𝟙 _) ≫ (E.functor.map f).app l ≫ (E.functor.obj m).map (𝟙 l) := h₁
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, Preadditive.neg_comp,
    Category.id_comp] at h₁
  have h₂ : (E.functor.map f).app l = 0 := by
    refine (smul_eq_zero.1 (?_ : (2 : k) • (E.functor.map f).app l = 0)).resolve_left
      (NeZero.ne 2)
    nth_rewrite 1 [two_smul, h₁]
    exact neg_add_cancel _
  refine hz ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← NatTrans.id_app, ← E.functor.map_id, ← hfg, E.functor.map_comp, NatTrans.comp_app, h₂,
    zero_comp]

/-- Change of the presentations: if `γ : H ⟶ H'` is the product of `α` and `β` through `e`
and `e'`, then for isomorphisms `φ : H₁ ≅ H` and `ψ : H' ≅ H₁'` of 2-morphisms the composite
`φ ≫ γ ≫ ψ` is their product through the presentations `φ ≫ e` of `H₁` and `ψ⁻¹ ≫ e'` of
`H₁'`. -/
theorem IsProductTransformation.iso_comp {F F' : M ⟶ M'} {G G' : N ⟶ N'}
    {H H' H₁ H₁' : P ⟶ P'} {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'}
    {e : ProductComparison E E' F G H} {e' : ProductComparison E E' F' G' H'}
    (h : IsProductTransformation E E' e e' α β γ) (φ : H₁ ≅ H) (ψ : H' ≅ H₁') :
    IsProductTransformation E E'
      (fun m n => Hom.appIso φ ((E.functor.obj m).obj n) ≪≫ e m n)
      (fun m n => Hom.appIso ψ.symm ((E.functor.obj m).obj n) ≪≫ e' m n)
      α β (φ.hom ≫ γ ≫ ψ.hom) := by
  obtain ⟨he, he', hγ⟩ := h
  refine ⟨he.appIso_trans φ, he'.appIso_trans ψ.symm, fun m n => ?_⟩
  have h₁ : ψ.hom.1.app ((E.functor.obj m).obj n) ≫ ψ.inv.1.app ((E.functor.obj m).obj n) =
      𝟙 _ := (Hom.appIso ψ _).hom_inv_id
  simp only [Iso.trans_hom, Hom.appIso, Iso.symm_hom, Category.assoc]
  rw [BimodCatB.Hom.comp_val_app, BimodCatB.Hom.comp_val_app, Category.assoc, Category.assoc,
    reassoc_of% h₁, hγ m n]

/-- The dependence on the presentations: two products `γ` and `γ'` of the same pair of
3-morphisms, through whatever presentations of their common source and of their common
target, satisfy `γ' = φ ≫ γ ≫ ψ` for invertible 3-morphisms `φ` of the source and `ψ` of
the target. -/
theorem IsProductTransformation.exists_iso_comp {F F' : M ⟶ M'} {G G' : N ⟶ N'}
    {H H' : P ⟶ P'} {α : F ⟶ F'} {β : G ⟶ G'} {γ γ' : H ⟶ H'}
    {e₁ e₂ : ProductComparison E E' F G H} {e₁' e₂' : ProductComparison E E' F' G' H'}
    (h : IsProductTransformation E E' e₁ e₁' α β γ)
    (h' : IsProductTransformation E E' e₂ e₂' α β γ') :
    ∃ (φ : H ≅ H) (ψ : H' ≅ H'), γ' = φ.hom ≫ γ ≫ ψ.hom := by
  obtain ⟨he₁, he₁', hγ⟩ := h
  obtain ⟨he₂, he₂', hγ'⟩ := h'
  have := P'.isLocallyPresentable
  obtain ⟨φ, hφ⟩ := he₂.exists_iso he₁
  obtain ⟨ψ, hψ⟩ := he₁'.exists_iso he₂'
  refine ⟨φ, ψ, Subtype.ext (E.isDeligneKellyProduct.natTrans_ext H.isCocontinuousLinear
    H'.isCocontinuousLinear fun m n => ?_)⟩
  change γ'.1.app _ = φ.hom.1.app _ ≫ γ.1.app _ ≫ ψ.hom.1.app _
  rw [hφ, hψ]
  simp only [Category.assoc]
  rw [← Category.assoc (γ.1.app _), hγ m n, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc]
  have h₂ := hγ' m n
  rw [← Iso.eq_comp_inv] at h₂
  rw [h₂]
  simp only [Category.assoc]

end Product


end BimodCatB

end PrTensor
