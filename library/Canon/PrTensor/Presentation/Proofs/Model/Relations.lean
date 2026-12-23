import Canon.Other.Proofs.HigherCategory.BraidedMorita.Product
import Canon.Other.Proofs.HigherCategory.TensorMorita.Composition
import Mathlib.CategoryTheory.Products.Basic

/-!
# Composites and products of cells of presentable tensor categories

The relations from which the cells of the model of the Morita 3-category are composed and
multiplied, stated on bundled presentable tensor categories and bimodules: induced bimodule
functors and transformations between balanced Deligne–Kelly products, and componentwise products
of bimodules, of bimodule functors and of transformations.

## Main definitions

* `BraidedDualizability.TensModel.HorizontalComposite`: a bimodule functor induced on balanced
  products by two bimodule functors.
* `BraidedDualizability.TensModel.BimoduleProduct`: a bimodule as the product of two.
* `BraidedDualizability.TensModel.FunctorProduct`: a bimodule functor as the product of two.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear
open Canon

namespace BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k]

section Horizontal

variable {C D E : TensorCat.{u, u, u + 1} k} {M M' : TensorCatBimodule C D}
  {N N' : TensorCatBimodule D E} {P P' : TensorCatBimodule C E}

/-- Data exhibiting `H : P ⟶ P'` as the horizontal composite of `F : M ⟶ M'` and `G : N ⟶ N'`,
the functor that they induce between the balanced Deligne–Kelly products `B : M × N ⟶ P` and
`B' : M' × N' ⟶ P'`: both are universal, and a natural isomorphism `H (B m n) ≅ B' (F m) (G n)`
commutes with the balancings and with the comparisons of the outer actions. This determines `H` up
to isomorphism.


-/
structure HorizontalComposite
    (B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier)
    (B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier P'.carrier)
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier)
    (G : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier)
    (H : BimoduleFunctor k C.carrier E.carrier P.carrier P'.carrier) where
  /-- The source `P` is the balanced Deligne–Kelly product of `M` and `N`. -/
  source_universal : B.toBalancedFunctor.IsBalancedDeligneKellyProduct
  /-- The target `P'` is the balanced Deligne–Kelly product of `M'` and `N'`. -/
  target_universal : B'.toBalancedFunctor.IsBalancedDeligneKellyProduct
  /-- The comparison on an object `B m n`. -/
  iso (m : M.carrier) (n : N.carrier) :
    H.toFunctor.obj ((B.toFunctor.obj m).obj n) ≅
      (B'.toFunctor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)
  /-- It is natural in the object of `M`. -/
  naturality_left {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier) :
    H.toFunctor.map ((B.toFunctor.map f).app n) ≫ (iso m' n).hom =
      (iso m n).hom ≫ (B'.toFunctor.map (F.toFunctor.map f)).app (G.toFunctor.obj n)
  /-- It is natural in the object of `N`. -/
  naturality_right (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n') :
    H.toFunctor.map ((B.toFunctor.obj m).map g) ≫ (iso m n').hom =
      (iso m n).hom ≫ (B'.toFunctor.obj (F.toFunctor.obj m)).map (G.toFunctor.map g)
  /-- It commutes with the balancings. -/
  balance (m : M.carrier) (d : D.carrier) (n : N.carrier) :
    H.toFunctor.map (B.balance m d n).hom ≫ (iso m (d ⊙ₗ n)).hom =
      (iso (m ⊙ᵣ d) n).hom ≫
        (B'.toFunctor.map (δᵣ F.toFunctor m d)).app (G.toFunctor.obj n) ≫
          (B'.balance (F.toFunctor.obj m) d (G.toFunctor.obj n)).hom ≫
            (B'.toFunctor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor d n)
  /-- It commutes with the comparisons of the outer left action. -/
  leftAction (c : C.carrier) (m : M.carrier) (n : N.carrier) :
    μₗ H.toFunctor c ((B.toFunctor.obj m).obj n) ≫ H.toFunctor.map (B.leftIso c m n).hom ≫
        (iso (c ⊙ₗ m) n).hom =
      c ⊴ₗ (iso m n).hom ≫
        (B'.leftIso c (F.toFunctor.obj m) (G.toFunctor.obj n)).hom ≫
          (B'.toFunctor.map (μₗ F.toFunctor c m)).app (G.toFunctor.obj n)
  /-- It commutes with the comparisons of the outer right action. -/
  rightAction (m : M.carrier) (n : N.carrier) (e : E.carrier) :
    μᵣ H.toFunctor ((B.toFunctor.obj m).obj n) e ≫ H.toFunctor.map (B.rightIso m n e).hom ≫
        (iso m (n ⊙ᵣ e)).hom =
      (iso m n).hom ⊵ᵣ e ≫
        (B'.rightIso (F.toFunctor.obj m) (G.toFunctor.obj n) e).hom ≫
          (B'.toFunctor.obj (F.toFunctor.obj m)).map (μᵣ G.toFunctor n e)

/-- The transformation `ζ` is the horizontal composite of `η` and `θ`: on an object `B m n` it is
`B' (η m) (θ n)`, read through the two comparisons.

-/
def HorizontalComposite.IsHorizontalTransformation
    {B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier}
    {B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier P'.carrier}
    {F F₁ : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
    {G G₁ : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier}
    {H H₁ : BimoduleFunctor k C.carrier E.carrier P.carrier P'.carrier}
    (h : HorizontalComposite B B' F G H)
    (h₁ : HorizontalComposite B B' F₁ G₁ H₁)
    (η : F ⟶ F₁) (θ : G ⟶ G₁) (ζ : H ⟶ H₁) : Prop :=
  ∀ (m : M.carrier) (n : N.carrier),
    ζ.toNatTrans.app ((B.toFunctor.obj m).obj n) ≫ (h₁.iso m n).hom =
      (h.iso m n).hom ≫ (B'.toFunctor.map (η.toNatTrans.app m)).app (G.toFunctor.obj n) ≫
        (B'.toFunctor.obj (F₁.toFunctor.obj m)).map (θ.toNatTrans.app n)

end Horizontal

section Product

variable {C C' P D D' Q : TensorCat.{u, u, u + 1} k}

/-- Data exhibiting the bimodule category `R` between Deligne–Kelly products `P` and `Q` as the
Deligne–Kelly product of a `C`-`D`-bimodule category `M` and a `C'`-`D'`-bimodule category `M'`: a
Deligne–Kelly product `M × M' ⟶ R` with coherent comparisons saying that the products act
componentwise. -/
structure BimoduleProduct
    (eC : TensorCatProduct C C' P) (eD : TensorCatProduct D D' Q)
    (M : TensorCatBimodule C D)
    (M' : TensorCatBimodule C' D')
    (R : TensorCatBimodule P Q) where
  /-- The functor to the product. -/
  box : M.carrier × M'.carrier ⥤ R.carrier
  /-- It is a Deligne–Kelly product. -/
  isDeligneKellyProduct : IsDeligneKellyProduct k (Functor.curry.obj box)
  /-- The left action is componentwise. -/
  leftIso (c : C.carrier × C'.carrier) (m : M.carrier × M'.carrier) :
    eC.box.obj c ⊙ₗ box.obj m ≅ box.obj (c.1 ⊙ₗ m.1, c.2 ⊙ₗ m.2)
  /-- The comparison of the left actions is natural. -/
  leftIso_naturality {c c' : C.carrier × C'.carrier} (f : c ⟶ c')
      {m m' : M.carrier × M'.carrier} (g : m ⟶ m') :
    (eC.box.map f ⊙ₗₘ box.map g) ≫ (leftIso c' m').hom =
      (leftIso c m).hom ≫
        box.map ((f.1 ⊙ₗₘ g.1, f.2 ⊙ₗₘ g.2) :
          (c.1 ⊙ₗ m.1, c.2 ⊙ₗ m.2) ⟶ (c'.1 ⊙ₗ m'.1, c'.2 ⊙ₗ m'.2))
  /-- Associativity of the comparison of the left actions. -/
  leftIso_assoc (c c' : C.carrier × C'.carrier) (m : M.carrier × M'.carrier) :
    Functor.LaxMonoidal.μ eC.box c c' ⊵ₗ box.obj m ≫ (leftIso (c ⊗ c') m).hom ≫
        box.map (((MonoidalLeftAction.actionAssocIso c.1 c'.1 m.1).hom,
          (MonoidalLeftAction.actionAssocIso c.2 c'.2 m.2).hom) :
          ((c ⊗ c').1 ⊙ₗ m.1, (c ⊗ c').2 ⊙ₗ m.2) ⟶
            (c.1 ⊙ₗ c'.1 ⊙ₗ m.1, c.2 ⊙ₗ c'.2 ⊙ₗ m.2)) =
      (MonoidalLeftAction.actionAssocIso (eC.box.obj c) (eC.box.obj c') (box.obj m)).hom ≫
        eC.box.obj c ⊴ₗ (leftIso c' m).hom ≫ (leftIso c (c'.1 ⊙ₗ m.1, c'.2 ⊙ₗ m.2)).hom
  /-- Unitality of the comparison of the left actions. -/
  leftIso_unit (m : M.carrier × M'.carrier) :
    Functor.LaxMonoidal.ε eC.box ⊵ₗ box.obj m ≫ (leftIso (𝟙_ _) m).hom ≫
        box.map (((MonoidalLeftAction.actionUnitIso m.1).hom,
          (MonoidalLeftAction.actionUnitIso m.2).hom) :
          ((𝟙_ (C.carrier × C'.carrier)).1 ⊙ₗ m.1, (𝟙_ (C.carrier × C'.carrier)).2 ⊙ₗ m.2) ⟶
            (m.1, m.2)) =
      (MonoidalLeftAction.actionUnitIso (box.obj m)).hom
  /-- The right action is componentwise. -/
  rightIso (m : M.carrier × M'.carrier) (d : D.carrier × D'.carrier) :
    box.obj m ⊙ᵣ eD.box.obj d ≅ box.obj (m.1 ⊙ᵣ d.1, m.2 ⊙ᵣ d.2)
  /-- The comparison of the right actions is natural. -/
  rightIso_naturality {m m' : M.carrier × M'.carrier} (g : m ⟶ m')
      {d d' : D.carrier × D'.carrier} (f : d ⟶ d') :
    (box.map g ⊙ᵣₘ eD.box.map f) ≫ (rightIso m' d').hom =
      (rightIso m d).hom ≫
        box.map ((g.1 ⊙ᵣₘ f.1, g.2 ⊙ᵣₘ f.2) :
          (m.1 ⊙ᵣ d.1, m.2 ⊙ᵣ d.2) ⟶ (m'.1 ⊙ᵣ d'.1, m'.2 ⊙ᵣ d'.2))
  /-- Associativity of the comparison of the right actions. -/
  rightIso_assoc (m : M.carrier × M'.carrier) (d d' : D.carrier × D'.carrier) :
    box.obj m ⊴ᵣ Functor.LaxMonoidal.μ eD.box d d' ≫ (rightIso m (d ⊗ d')).hom ≫
        box.map (((MonoidalRightAction.actionAssocIso m.1 d.1 d'.1).hom,
          (MonoidalRightAction.actionAssocIso m.2 d.2 d'.2).hom) :
          (m.1 ⊙ᵣ (d ⊗ d').1, m.2 ⊙ᵣ (d ⊗ d').2) ⟶
            ((m.1 ⊙ᵣ d.1) ⊙ᵣ d'.1, (m.2 ⊙ᵣ d.2) ⊙ᵣ d'.2)) =
      (MonoidalRightAction.actionAssocIso (box.obj m) (eD.box.obj d) (eD.box.obj d')).hom ≫
        (rightIso m d).hom ⊵ᵣ eD.box.obj d' ≫ (rightIso (m.1 ⊙ᵣ d.1, m.2 ⊙ᵣ d.2) d').hom
  /-- Unitality of the comparison of the right actions. -/
  rightIso_unit (m : M.carrier × M'.carrier) :
    box.obj m ⊴ᵣ Functor.LaxMonoidal.ε eD.box ≫ (rightIso m (𝟙_ _)).hom ≫
        box.map (((MonoidalRightAction.actionUnitIso m.1).hom,
          (MonoidalRightAction.actionUnitIso m.2).hom) :
          (m.1 ⊙ᵣ (𝟙_ (D.carrier × D'.carrier)).1, m.2 ⊙ᵣ (𝟙_ (D.carrier × D'.carrier)).2) ⟶
            (m.1, m.2)) =
      (MonoidalRightAction.actionUnitIso (box.obj m)).hom
  /-- The comparisons carry the middle isomorphisms of `M` and `M'` to that of `R`. -/
  middle (c : C.carrier × C'.carrier) (m : M.carrier × M'.carrier)
      (d : D.carrier × D'.carrier) :
    (leftIso c m).hom ⊵ᵣ eD.box.obj d ≫ (rightIso (c.1 ⊙ₗ m.1, c.2 ⊙ₗ m.2) d).hom ≫
        box.map (((BimoduleCategory.middle k c.1 m.1 d.1).hom,
          (BimoduleCategory.middle k c.2 m.2 d.2).hom) :
          ((c.1 ⊙ₗ m.1) ⊙ᵣ d.1, (c.2 ⊙ₗ m.2) ⊙ᵣ d.2) ⟶
            (c.1 ⊙ₗ (m.1 ⊙ᵣ d.1), c.2 ⊙ₗ (m.2 ⊙ᵣ d.2))) =
      (BimoduleCategory.middle k (eC.box.obj c) (box.obj m) (eD.box.obj d)).hom ≫
        eC.box.obj c ⊴ₗ (rightIso m d).hom ≫ (leftIso c (m.1 ⊙ᵣ d.1, m.2 ⊙ᵣ d.2)).hom

variable {eC : TensorCatProduct C C' P}
  {eD : TensorCatProduct D D' Q}
  {M N : TensorCatBimodule C D}
  {M' N' : TensorCatBimodule C' D'}
  {R S : TensorCatBimodule P Q}

/-- Data exhibiting `H : R ⟶ S` as the Deligne–Kelly product of `F : M ⟶ N` and `F' : M' ⟶ N'`: a
natural isomorphism with the componentwise functor on the objects `m ⊠ m'`, commuting with both
actions.

-/
structure FunctorProduct
    (eM : BimoduleProduct eC eD M M' R)
    (eN : BimoduleProduct eC eD N N' S)
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
    (F' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier)
    (H : BimoduleFunctor k P.carrier Q.carrier R.carrier S.carrier) where
  /-- The comparison with the componentwise functor. -/
  iso : eM.box ⋙ H.toFunctor ≅ F.toFunctor.prod F'.toFunctor ⋙ eN.box
  /-- It commutes with the left actions. -/
  leftAction (c : C.carrier × C'.carrier) (m : M.carrier × M'.carrier) :
    μₗ H.toFunctor (eC.box.obj c) (eM.box.obj m) ≫ H.toFunctor.map (eM.leftIso c m).hom ≫
        iso.hom.app (c.1 ⊙ₗ m.1, c.2 ⊙ₗ m.2) =
      eC.box.obj c ⊴ₗ iso.hom.app m ≫
        (eN.leftIso c (F.toFunctor.obj m.1, F'.toFunctor.obj m.2)).hom ≫
          eN.box.map ((μₗ F.toFunctor c.1 m.1, μₗ F'.toFunctor c.2 m.2) :
            (c.1 ⊙ₗ F.toFunctor.obj m.1, c.2 ⊙ₗ F'.toFunctor.obj m.2) ⟶
              (F.toFunctor.obj (c.1 ⊙ₗ m.1), F'.toFunctor.obj (c.2 ⊙ₗ m.2)))
  /-- It commutes with the right actions. -/
  rightAction (m : M.carrier × M'.carrier) (d : D.carrier × D'.carrier) :
    μᵣ H.toFunctor (eM.box.obj m) (eD.box.obj d) ≫ H.toFunctor.map (eM.rightIso m d).hom ≫
        iso.hom.app (m.1 ⊙ᵣ d.1, m.2 ⊙ᵣ d.2) =
      iso.hom.app m ⊵ᵣ eD.box.obj d ≫
        (eN.rightIso (F.toFunctor.obj m.1, F'.toFunctor.obj m.2) d).hom ≫
          eN.box.map ((μᵣ F.toFunctor m.1 d.1, μᵣ F'.toFunctor m.2 d.2) :
            (F.toFunctor.obj m.1 ⊙ᵣ d.1, F'.toFunctor.obj m.2 ⊙ᵣ d.2) ⟶
              (F.toFunctor.obj (m.1 ⊙ᵣ d.1), F'.toFunctor.obj (m.2 ⊙ᵣ d.2)))

variable {eM : BimoduleProduct eC eD M M' R}
  {eN : BimoduleProduct eC eD N N' S}

/-- The transformation `ζ` is the Deligne–Kelly product of `η` and `η'`: on an object `m ⊠ m'` it is
`η m ⊠ η' m'`, read through the two comparisons.

-/
def FunctorProduct.IsExternalTransformation
    {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
    {F' G' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
    {H K : BimoduleFunctor k P.carrier Q.carrier R.carrier S.carrier}
    (h : FunctorProduct eM eN F F' H)
    (h' : FunctorProduct eM eN G G' K)
    (η : F ⟶ G) (η' : F' ⟶ G') (ζ : H ⟶ K) : Prop :=
  ∀ m : M.carrier × M'.carrier,
    ζ.toNatTrans.app (eM.box.obj m) ≫ h'.iso.hom.app m =
      h.iso.hom.app m ≫ eN.box.map ((η.toNatTrans.app m.1, η'.toNatTrans.app m.2) :
        (F.toFunctor.obj m.1, F'.toFunctor.obj m.2) ⟶ (G.toFunctor.obj m.1, G'.toFunctor.obj m.2))

end Product

end BraidedDualizability.TensModel
