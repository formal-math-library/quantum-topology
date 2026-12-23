import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.PlaneSide
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SideActionMul
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SideActionProduct
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ProductPrecomp
import Canon.PrTensor.Presentation.Proofs.Model4.Product.PlaneFlip

/-!
# The boxes over a point act on the rows ending there

A constant plane over a point of a plane acts on every row ending at the point by composition in
the other direction. Acting twice multiplies in the reversed order, so the action is multiplicative
for the reversed braiding.

## Main definitions

* `BraidedDualizability.BrTensModel.Plane.rightSideAction`: the action;
* `BraidedDualizability.BrTensModel.Plane.rightSideMul`: its multiplicativity.

## Main results

* `BraidedDualizability.BrTensModel.braiding_tensor_midSwap`: the braiding of two products
  exchanges the middle factors and braids the pairs.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

/-- The braiding of two tensor products followed by the inverse exchange of the middle factors is
the exchange followed by the two braidings. -/
theorem braiding_tensor_midSwap {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    (a b c d : C) :
    (β_ (a ⊗ b) (c ⊗ d)).hom ≫ midSwap c (β_ a d).inv b =
      tensorμ a b c d ≫ ((β_ a c).hom ⊗ₘ (β_ b d).hom) := by
  have e : (β_ (a ⊗ b) (c ⊗ d)).hom =
      (tensorμ a b c d ≫ ((β_ a c).hom ⊗ₘ (β_ b d).hom)) ≫ tensorμ c a d b := by
    simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_right_hom, tensorHom_def,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
    monoidal
  have e' : tensorμ c a d b ≫ midSwap c (β_ a d).inv b = 𝟙 _ := by simp [tensorμ, midSwap]
  rw [e, Category.assoc, e', Category.comp_id]

namespace Plane

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (V : Plane k Q P) {i j : P}
  (G : PlaneHom (braidedPlane A Q).transpose
    (V.restrict OrderHom.id (OrderHom.const (Fin 1) j))) (h : i ≤ j)

/-- Composition with the images of the constant plane on the right. -/
def rightProduct :
    CollageProduct ((braidedPlane A Q).col 0 0 le_rfl) (V.row i j h) (V.row i j h) :=
  (V.vprod h le_rfl).flip.precomp (V.sideHom G) (CollageHom.id _)

/-- The unit acts trivially on the right. -/
def rightUnitAct {p q : Q} (g : p ≤ q) :
    ((V.rightProduct G h).functor p q g).obj (𝟙_ A.Obj) ≅ 𝟭 _ :=
  ((V.vprod h le_rfl).functor p q g).flip.mapIso (V.sideε G g).symm ≪≫ V.vrightUnitor h g

/-- The unit acts trivially on composites. -/
theorem rightUnitAct_comp {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (m : (V.row i j h).Cell p q g)
    (n : (V.row i j h).Cell q r g') :
    ((V.vprod h le_rfl).interchange g g' m ((V.side G g).obj (𝟙_ A.Obj)) n
          ((V.side G g').obj (𝟙_ A.Obj))).hom ≫
        (V.vprod h le_rfl).map (g.trans g') (𝟙 ((V.row i j h).mul g g' m n))
            ((V.sideν G g g' (𝟙_ A.Obj) (𝟙_ A.Obj)).hom ≫
              (V.side G (g.trans g')).map (λ_ (𝟙_ A.Obj)).hom ≫ (V.sideε G (g.trans g')).inv) ≫
          (V.vrightUnitor h (g.trans g')).hom.app ((V.row i j h).mul g g' m n) =
      (V.row i j h).mulHom g g'
        ((V.vprod h le_rfl).map g (𝟙 m) (V.sideε G g).inv ≫ (V.vrightUnitor h g).hom.app m)
        ((V.vprod h le_rfl).map g' (𝟙 n) (V.sideε G g').inv ≫
          (V.vrightUnitor h g').hom.app n) := by
  have n₁ := (V.vprod h le_rfl).interchange_naturality g g' (𝟙 m) (V.sideε G g).inv (𝟙 n)
    (V.sideε G g').inv
  have t := V.vrightUnitor_comp h g g' m n
  have e : (V.sideν G g g' (𝟙_ A.Obj) (𝟙_ A.Obj)).hom ≫
      (V.side G (g.trans g')).map (λ_ (𝟙_ A.Obj)).hom ≫ (V.sideε G (g.trans g')).inv =
        (V.row j j le_rfl).mulHom g g' (V.sideε G g).inv (V.sideε G g').inv ≫
          ((V.vpoint j).compIso g g').hom := by
    rw [← cancel_mono (V.sideε G (g.trans g')).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Category.assoc, ← V.side_unit G g g',
      Collage.mulHom_comp_assoc, Iso.inv_hom_id, Iso.inv_hom_id, Collage.mulHom_id,
      Category.id_comp]
  rw [← Collage.mulHom_comp, ← t, e, reassoc_of% n₁, CollageProduct.map_comp_assoc,
    Collage.mulHom_id, Category.comp_id]

/-- The unit of the action over a point. -/
theorem rightUnitAct_unit (p : Q) :
    ((V.vprod h le_rfl).unitIso p).hom ≫
        (V.vprod h le_rfl).map le_rfl (𝟙 _)
            (((V.vpoint j).unitIso p).hom ≫ (V.sideε G (le_refl p)).hom) ≫
          (V.vprod h le_rfl).map le_rfl (𝟙 _) (V.sideε G (le_refl p)).inv ≫
            (V.vrightUnitor h (le_refl p)).hom.app ((V.row i j h).unit p) = 𝟙 _ := by
  rw [CollageProduct.map_comp_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Category.comp_id]
  exact V.vrightUnitor_unit h p

/-- A morphism of the second factor of a product, through the exchanged bifunctor. -/
theorem collageProduct_flip_app {B B' C : Collage k Q} (Φ : CollageProduct B B' C) {p q : Q}
    (g : p ≤ q) (X : B.Cell p q g) {Y Y' : B'.Cell p q g} (f : Y ⟶ Y') :
    ((Φ.functor p q g).flip.map f).app X = Φ.map g (𝟙 X) f := by
  simp [bimap]

/-- The action on the right. -/
def rightSideAction : SideAction (V.row i j h) A.Obj :=
  SideAction.ofProduct (V.rightProduct G h) (V.rightUnitAct G h)
    (fun {p q r} g g' m n ↦ by
      refine Eq.trans ?_ ((V.rightUnitAct_comp G h g g' m n).trans ?_)
      · let Φ := V.vprod h le_rfl
        change ((Φ.interchange g g' m _ n _).hom ≫
            Φ.flip.map (g.trans g') (V.sideν G g g' _ _).hom (𝟙 _)) ≫
          Φ.flip.map (g.trans g') ((V.side G (g.trans g')).map (λ_ (𝟙_ A.Obj)).hom) (𝟙 _) ≫
            ((Φ.functor p r (g.trans g')).flip.map (V.sideε G (g.trans g')).inv).app _ ≫
              (V.vrightUnitor h (g.trans g')).hom.app _ = _
        erw [collageProduct_flip_map, collageProduct_flip_map, collageProduct_flip_app,
          Category.assoc, CollageProduct.map_comp_assoc, CollageProduct.map_comp_assoc]
        simp only [Category.assoc, Category.comp_id]
        rfl
      · refine congrArg₂ (fun u v ↦ (V.row i j h).mulHom g g' u v) ?_ ?_ <;>
          exact congrArg (· ≫ _) (collageProduct_flip_app _ _ _ _).symm)
    fun p ↦ by
      refine (Iso.comp_hom_eq_id ((V.rightUnitAct G h (le_refl p)).app _)).1 ?_
      refine Eq.trans ?_ (V.rightUnitAct_unit G h p)
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      refine congrArg₂ (· ≫ ·) ?_ (congrArg (· ≫ _) (collageProduct_flip_app _ _ _ _))
      refine (collageProduct_flip_map (V.vprod h le_rfl) _ _ _).trans ?_
      exact congrArg (fun u ↦ (V.vprod h le_rfl).map le_rfl (𝟙 _) u) (V.side_point G p).symm

/-- The action on a pair of morphisms composes them with the first factor second. -/
theorem rightSideAction_map {p q : Q} (g : p ≤ q) {x x' : A.Obj} (f : x ⟶ x')
    {m m' : (V.row i j h).Cell p q g} (φ : m ⟶ m') :
    (V.rightSideAction G h).map g f φ = (V.vprod h le_rfl).map g φ ((V.side G g).map f) :=
  collageProduct_flip_map (V.vprod h le_rfl) g ((V.side G g).map f) φ

/-- The comparison of the action. -/
theorem rightSideAction_Φ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (x y : A.Obj)
    (m : (V.row i j h).Cell p q g) (n : (V.row i j h).Cell q r g') :
    ((V.rightSideAction G h).Φ g g' x m y n).hom =
      ((V.vprod h le_rfl).interchange g g' m ((V.side G g).obj x) n ((V.side G g').obj y)).hom ≫
        (V.vprod h le_rfl).map (g.trans g') (𝟙 _) (V.sideν G g g' x y).hom :=
  congrArg (fun u ↦ _ ≫ u) (collageProduct_flip_map (V.vprod h le_rfl) _ _ _)

/-- Acting twice on the right is acting by the tensor product. -/
def rightTwice {p q : Q} (g : p ≤ q) (x y : A.Obj) (m : (V.row i j h).Cell p q g) :
    (V.vprod h le_rfl).obj g ((V.vprod h le_rfl).obj g m ((V.side G g).obj y))
        ((V.side G g).obj x) ≅
      (V.vprod h le_rfl).obj g m ((V.side G g).obj (x ⊗ y)) :=
  V.vassoc h le_rfl le_rfl g m ((V.side G g).obj y) ((V.side G g).obj x) ≪≫
    (V.vprod h le_rfl).mapIso g (Iso.refl m)
      (V.sideμ G g y x ≪≫ (V.side G g).mapIso (β_ y x))

/-- The comparison of two actions in turn is natural. -/
theorem rightTwice_naturality {p q : Q} (g : p ≤ q) {x x' y y' : A.Obj} (f : x ⟶ x') (f' : y ⟶ y')
    {m m' : (V.row i j h).Cell p q g} (φ : m ⟶ m') :
    (V.vprod h le_rfl).map g ((V.vprod h le_rfl).map g φ ((V.side G g).map f'))
          ((V.side G g).map f) ≫
        (V.rightTwice G h g x' y' m').hom =
      (V.rightTwice G h g x y m).hom ≫
        (V.vprod h le_rfl).map g φ ((V.side G g).map (f ⊗ₘ f')) := by
  have a : (V.vprod h le_rfl).map g ((V.vprod h le_rfl).map g φ ((V.side G g).map f'))
        ((V.side G g).map f) ≫ (V.vassoc h le_rfl le_rfl g m' _ _).hom =
      (V.vassoc h le_rfl le_rfl g m _ _).hom ≫ (V.vprod h le_rfl).map g φ
          ((V.vprod (le_refl j) (le_refl j)).map g ((V.side G g).map f') ((V.side G g).map f)) :=
    (V.col p q g).assoc_naturality h le_rfl le_rfl φ ((V.side G g).map f') ((V.side G g).map f)
  have b : (V.vprod (le_refl j) (le_refl j)).map g ((V.side G g).map f') ((V.side G g).map f) ≫
      (V.sideμ G g y' x').hom = (V.sideμ G g y x).hom ≫ (V.side G g).map (f' ⊗ₘ f) := by
    rw [tensorHom_def]
    exact G.vμ_naturality (p := 0) (q := 0) (r := 0) le_rfl le_rfl g f' f
  simp only [rightTwice, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    CollageProduct.mapIso_hom, Iso.refl_hom, CollageProduct.map_comp]
  rw [reassoc_of% a, CollageProduct.map_comp, reassoc_of% b, ← Functor.map_comp,
    BraidedCategory.braiding_naturality, Functor.map_comp, Category.comp_id, Category.id_comp]

/-- Acting twice respects composites, the middle factors being exchanged by the reversed
braiding. -/
theorem rightTwice_exchange {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (x x' y y' : A.Obj)
    (m : (V.row i j h).Cell p q g) (n : (V.row i j h).Cell q r g') :
    (((V.vprod h le_rfl).interchange g g'
            ((V.vprod h le_rfl).obj g m ((V.side G g).obj x')) ((V.side G g).obj x)
            ((V.vprod h le_rfl).obj g' n ((V.side G g').obj y')) ((V.side G g').obj y)).hom ≫
        (V.vprod h le_rfl).map (g.trans g') (𝟙 _) (V.sideν G g g' x y).hom) ≫
      (V.vprod h le_rfl).map (g.trans g')
          (((V.vprod h le_rfl).interchange g g' m ((V.side G g).obj x') n
                ((V.side G g').obj y')).hom ≫
            (V.vprod h le_rfl).map (g.trans g') (𝟙 _) (V.sideν G g g' x' y').hom)
          ((V.side G (g.trans g')).map (𝟙 (x ⊗ y))) ≫
        (V.rightTwice G h (g.trans g') (x ⊗ y) (x' ⊗ y') ((V.row i j h).mul g g' m n)).hom ≫
          (V.vprod h le_rfl).map (g.trans g') (𝟙 _)
            ((V.side G (g.trans g')).map (midSwap x (β_ x' y).inv y')) =
      (V.row i j h).mulHom g g' (V.rightTwice G h g x x' m).hom (V.rightTwice G h g' y y' n).hom ≫
        ((V.vprod h le_rfl).interchange g g' m ((V.side G g).obj (x ⊗ x')) n
              ((V.side G g').obj (y ⊗ y'))).hom ≫
          (V.vprod h le_rfl).map (g.trans g') (𝟙 _) (V.sideν G g g' (x ⊗ x') (y ⊗ y')).hom := by
  have va := V.vassoc_comp h (le_refl j) (le_refl j) g g' m ((V.side G g).obj x')
    ((V.side G g).obj x) n ((V.side G g').obj y') ((V.side G g').obj y)
  have a : (V.vprod h le_rfl).map (g.trans g')
        ((V.vprod h le_rfl).map (g.trans g') (𝟙 ((V.row i j h).mul g g' m n))
          (V.sideν G g g' x' y').hom) (V.sideν G g g' x y).hom ≫
          (V.vassoc h le_rfl le_rfl (g.trans g') _ _ _).hom =
      (V.vassoc h le_rfl le_rfl (g.trans g') _ _ _).hom ≫
        (V.vprod h le_rfl).map (g.trans g') (𝟙 _)
          ((V.vprod (le_refl j) (le_refl j)).map (g.trans g') (V.sideν G g g' x' y').hom
            (V.sideν G g g' x y).hom) :=
    (V.col p r (g.trans g')).assoc_naturality h le_rfl le_rfl
      (𝟙 ((V.row i j h).mul g g' m n)) (V.sideν G g g' x' y').hom (V.sideν G g g' x y).hom
  have n₁ := (V.vprod h le_rfl).interchange_naturality g g' (𝟙 m)
    ((V.sideμ G g x' x).hom ≫ (V.side G g).map (β_ x' x).hom) (𝟙 n)
    ((V.sideμ G g' y' y).hom ≫ (V.side G g').map (β_ y' y).hom)
  have b : (V.row j j le_rfl).mulHom g g' ((V.side G g).map (β_ x' x).hom)
        ((V.side G g').map (β_ y' y).hom) ≫ (V.sideν G g g' (x ⊗ x') (y ⊗ y')).hom =
      (V.sideν G g g' (x' ⊗ x) (y' ⊗ y)).hom ≫
        (V.side G (g.trans g')).map ((β_ x' x).hom ⊗ₘ (β_ y' y).hom) := by
    rw [tensorHom_def]
    exact (V.sideHom G).μ_naturality g g' (β_ x' x).hom (β_ y' y).hom
  simp only [rightTwice, Iso.trans_hom, Functor.mapIso_hom, CollageProduct.mapIso_hom,
    Iso.refl_hom, CategoryTheory.Functor.map_id, Category.assoc]
  rw [← Collage.mulHom_comp, Category.assoc, reassoc_of% n₁]
  rw [CollageProduct.map_comp_assoc, Category.id_comp, Category.comp_id,
    CollageProduct.map_comp, Category.comp_id, Collage.mulHom_id, CollageProduct.map_comp,
    Category.comp_id, ← Collage.mulHom_comp]
  simp only [Category.assoc]
  rw [b, ← reassoc_of% (V.side_exchange G g g' x' x y' y)]
  rw [show (V.vprod h le_rfl).map (g.trans g')
        (((V.vprod h le_rfl).interchange g g' m ((V.side G g).obj x') n
              ((V.side G g').obj y')).hom ≫
          (V.vprod h le_rfl).map (g.trans g') (𝟙 _) (V.sideν G g g' x' y').hom)
        (V.sideν G g g' x y).hom =
      (V.vprod h le_rfl).map (g.trans g')
          ((V.vprod h le_rfl).interchange g g' m ((V.side G g).obj x') n
            ((V.side G g').obj y')).hom (𝟙 _) ≫
        (V.vprod h le_rfl).map (g.trans g')
          ((V.vprod h le_rfl).map (g.trans g') (𝟙 _) (V.sideν G g g' x' y').hom)
          (V.sideν G g g' x y).hom by
    rw [CollageProduct.map_comp, Category.id_comp]]
  rw [Category.assoc, reassoc_of% a, reassoc_of% va]
  simp only [CollageProduct.map_comp, Category.comp_id]
  rw [← Functor.map_comp, braiding_tensor_midSwap x' y' x y, Functor.map_comp]

/-- Acting last by the unit. -/
theorem rightTwice_unit_left {p q : Q} (g : p ≤ q) (y : A.Obj) (m : (V.row i j h).Cell p q g) :
    (V.rightTwice G h g (𝟙_ A.Obj) y m).hom ≫
        (V.vprod h le_rfl).map g (𝟙 m) ((V.side G g).map (λ_ y).hom) =
      (V.vprod h le_rfl).map g (𝟙 _) (V.sideε G g).inv ≫
        (V.vrightUnitor h g).hom.app ((V.vprod h le_rfl).obj g m ((V.side G g).obj y)) := by
  have b : (V.vprod (le_refl j) (le_refl j)).map g (𝟙 ((V.side G g).obj y)) (V.sideε G g).hom ≫
      (V.sideμ G g y (𝟙_ A.Obj)).hom ≫ (V.side G g).map (ρ_ y).hom =
        (V.vrightUnitor le_rfl g).hom.app ((V.side G g).obj y) := by
    refine Eq.trans (congrArg (· ≫ _) ?_) (G.vμ_ru (p := 0) (q := 0) (le_refl (0 : Fin 1)) g y)
    simp [bimap]
    rfl
  have c : (β_ y (𝟙_ A.Obj)).hom ≫ (λ_ y).hom = (ρ_ y).hom := by simp
  have a : (V.vprod h le_rfl).map g ((V.vprod h le_rfl).map g (𝟙 m) (𝟙 ((V.side G g).obj y)))
        (V.sideε G g).hom ≫ (V.vassoc h le_rfl le_rfl g m _ _).hom =
      (V.vassoc h le_rfl le_rfl g m _ _).hom ≫ (V.vprod h le_rfl).map g (𝟙 m)
        ((V.vprod (le_refl j) (le_refl j)).map g (𝟙 ((V.side G g).obj y)) (V.sideε G g).hom) :=
    (V.col p q g).assoc_naturality h le_rfl le_rfl (𝟙 m) (𝟙 ((V.side G g).obj y)) (V.sideε G g).hom
  have l : (V.vassoc h le_rfl le_rfl g m ((V.side G g).obj y) ((V.vpoint j).cell p q g)).hom ≫
      (V.vprod h le_rfl).map g (𝟙 m) ((V.vrightUnitor le_rfl g).hom.app ((V.side G g).obj y)) =
        (V.vrightUnitor h g).hom.app ((V.vprod h le_rfl).obj g m ((V.side G g).obj y)) := by
    refine Eq.trans ?_ ((V.col p q g).assoc_ru h le_rfl m ((V.side G g).obj y))
    simp [bimap]
    rfl
  rw [← cancel_epi ((V.vprod h le_rfl).mapIso g
    (Iso.refl ((V.vprod h le_rfl).obj g m ((V.side G g).obj y))) (V.sideε G g)).hom]
  simp only [rightTwice, Iso.trans_hom, Functor.mapIso_hom, CollageProduct.mapIso_hom,
    Iso.refl_hom, Category.assoc, CollageProduct.map_comp, Category.comp_id, ← Functor.map_comp,
    c, CollageProduct.map_comp_assoc, Iso.hom_inv_id, CollageProduct.map_id, Category.id_comp]
  rw [CollageProduct.map_id] at a
  rw [reassoc_of% a, CollageProduct.map_comp, Category.comp_id, b, l]

/-- Acting first by the unit. -/
theorem rightTwice_unit_right {p q : Q} (g : p ≤ q) (x : A.Obj) (m : (V.row i j h).Cell p q g) :
    (V.rightTwice G h g x (𝟙_ A.Obj) m).hom ≫
        (V.vprod h le_rfl).map g (𝟙 m) ((V.side G g).map (ρ_ x).hom) =
      (V.vprod h le_rfl).map g
        ((V.vprod h le_rfl).map g (𝟙 m) (V.sideε G g).inv ≫ (V.vrightUnitor h g).hom.app m)
        (𝟙 ((V.side G g).obj x)) := by
  have b : (V.vprod (le_refl j) (le_refl j)).map g (V.sideε G g).hom (𝟙 ((V.side G g).obj x)) ≫
      (V.sideμ G g (𝟙_ A.Obj) x).hom ≫ (V.side G g).map (λ_ x).hom =
        (V.vleftUnitor le_rfl g).hom.app ((V.side G g).obj x) := by
    rw [← CollageProduct.map_app]
    exact G.vμ_lu (p := 0) (q := 0) (le_refl (0 : Fin 1)) g x
  have c : (β_ (𝟙_ A.Obj) x).hom ≫ (ρ_ x).hom = (λ_ x).hom := by simp
  have a : (V.vprod h le_rfl).map g ((V.vprod h le_rfl).map g (𝟙 m) (V.sideε G g).hom)
        (𝟙 ((V.side G g).obj x)) ≫ (V.vassoc h le_rfl le_rfl g m _ _).hom =
      (V.vassoc h le_rfl le_rfl g m _ _).hom ≫ (V.vprod h le_rfl).map g (𝟙 m)
        ((V.vprod (le_refl j) (le_refl j)).map g (V.sideε G g).hom (𝟙 ((V.side G g).obj x))) :=
    (V.col p q g).assoc_naturality h le_rfl le_rfl (𝟙 m) (V.sideε G g).hom (𝟙 ((V.side G g).obj x))
  have t : (V.vassoc h le_rfl le_rfl g m ((V.vpoint j).cell p q g) ((V.side G g).obj x)).hom ≫
      (V.vprod h le_rfl).map g (𝟙 m) ((V.vleftUnitor le_rfl g).hom.app ((V.side G g).obj x)) =
        (V.vprod h le_rfl).map g ((V.vrightUnitor h g).hom.app m) (𝟙 ((V.side G g).obj x)) := by
    refine Eq.trans ?_ ((V.vtriangle h le_rfl g m ((V.side G g).obj x)).trans
      ((V.vprod h le_rfl).map_app g _ _))
    simp [bimap]
  rw [← cancel_epi ((V.vprod h le_rfl).mapIso g
    ((V.vprod h le_rfl).mapIso g (Iso.refl m) (V.sideε G g))
    (Iso.refl ((V.side G g).obj x))).hom]
  simp only [rightTwice, Iso.trans_hom, Functor.mapIso_hom, CollageProduct.mapIso_hom,
    Iso.refl_hom, Category.assoc, CollageProduct.map_comp, Category.comp_id, ← Functor.map_comp,
    c, CollageProduct.map_comp_assoc, Iso.hom_inv_id, CollageProduct.map_id, Category.id_comp]
  rw [reassoc_of% a, CollageProduct.map_comp, Category.comp_id, b, t]

/-- The action on the right is multiplicative for the reversed braiding. -/
def rightSideMul : (V.rightSideAction G h).Mul fun b b' ↦ (β_ b' b).symm where
  κ g x y m := V.rightTwice G h g x y m
  κ_naturality {p q} g x x' y y' f f' m m' φ := by
    erw [V.rightSideAction_map G h g f, V.rightSideAction_map G h g f',
      V.rightSideAction_map G h g (f ⊗ₘ f')]
    exact V.rightTwice_naturality G h g f f' φ
  κ_Φ g g' x x' y y' m n := by
    simp only [rightSideAction_Φ]
    erw [V.rightSideAction_map G h, V.rightSideAction_map G h]
    exact V.rightTwice_exchange G h g g' x x' y y' m n
  κ_unit_left g y m := by
    erw [V.rightSideAction_map G h]
    exact (V.rightTwice_unit_left G h g y m).trans
      (congrArg (· ≫ _) (collageProduct_flip_app _ _ _ _).symm)
  κ_unit_right g x m := by
    erw [V.rightSideAction_map G h, V.rightSideAction_map G h]
    refine (V.rightTwice_unit_right G h g x m).trans ?_
    exact congrArg₂ (fun u v ↦ (V.vprod h le_rfl).map g u v)
      (congrArg (· ≫ _) (collageProduct_flip_app _ _ _ _).symm) ((V.side G g).map_id x).symm

end Plane

end BraidedDualizability.BrTensModel

end
