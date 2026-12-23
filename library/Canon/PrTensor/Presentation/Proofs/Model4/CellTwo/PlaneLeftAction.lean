import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.PlaneSide
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SideActionMul
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SideActionProduct
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ProductPrecomp

/-!
# The boxes over a point act on the rows starting there

A constant plane over a point of a plane acts on every row starting at the point by composition
in the other direction. The action is multiplicative for the braiding.

## Main definitions

* `BraidedDualizability.BrTensModel.Plane.leftSideAction`: the action;
* `BraidedDualizability.BrTensModel.Plane.leftSideMul`: its multiplicativity.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

/-- Three morphisms of the first factor of a product, one after the other. -/
theorem collageProduct_map_three {k : Type u} [Field k] {Q : Type} [Preorder Q]
    {A B C : Collage k Q} (Φ : CollageProduct A B C) {p q : Q} (g : p ≤ q)
    {X X' X'' X''' : A.Cell p q g} (a : X ⟶ X') (b : X' ⟶ X'') (c : X'' ⟶ X''')
    (Y : B.Cell p q g) {Z : C.Cell p q g} (r : Φ.obj g X''' Y ⟶ Z) :
    Φ.map g a (𝟙 Y) ≫ Φ.map g b (𝟙 Y) ≫ ((Φ.functor p q g).map c).app Y ≫ r =
      Φ.map g (a ≫ b ≫ c) (𝟙 Y) ≫ r := by
  rw [CollageProduct.map_app, CollageProduct.map_comp_assoc, CollageProduct.map_comp_assoc,
    Category.comp_id, Category.comp_id, Category.assoc]

namespace Plane

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (V : Plane k Q P) {i j : P}
  (F : PlaneHom (braidedPlane A Q).transpose
    (V.restrict OrderHom.id (OrderHom.const (Fin 1) i))) (h : i ≤ j)

/-- Composition with the images of the constant plane on the left. -/
def leftProduct :
    CollageProduct ((braidedPlane A Q).col 0 0 le_rfl) (V.row i j h) (V.row i j h) :=
  (V.vprod le_rfl h).precomp (V.sideHom F) (CollageHom.id _)

/-- The unit acts trivially on the left. -/
def leftUnitAct {p q : Q} (g : p ≤ q) :
    ((V.leftProduct F h).functor p q g).obj (𝟙_ A.Obj) ≅ 𝟭 _ :=
  ((V.vprod le_rfl h).functor p q g).mapIso (V.sideε F g).symm ≪≫ V.vleftUnitor h g

/-- The unit acts trivially on composites. -/
theorem leftUnitAct_comp {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (m : (V.row i j h).Cell p q g)
    (n : (V.row i j h).Cell q r g') :
    ((V.vprod le_rfl h).interchange g g' ((V.side F g).obj (𝟙_ A.Obj)) m
          ((V.side F g').obj (𝟙_ A.Obj)) n).hom ≫
        (V.vprod le_rfl h).map (g.trans g')
            ((V.sideν F g g' (𝟙_ A.Obj) (𝟙_ A.Obj)).hom ≫
              (V.side F (g.trans g')).map (λ_ (𝟙_ A.Obj)).hom ≫ (V.sideε F (g.trans g')).inv)
            (𝟙 ((V.row i j h).mul g g' m n)) ≫
          (V.vleftUnitor h (g.trans g')).hom.app ((V.row i j h).mul g g' m n) =
      (V.row i j h).mulHom g g'
        ((V.vprod le_rfl h).map g (V.sideε F g).inv (𝟙 m) ≫ (V.vleftUnitor h g).hom.app m)
        ((V.vprod le_rfl h).map g' (V.sideε F g').inv (𝟙 n) ≫
          (V.vleftUnitor h g').hom.app n) := by
  have n₁ := (V.vprod le_rfl h).interchange_naturality g g' (V.sideε F g).inv (𝟙 m)
    (V.sideε F g').inv (𝟙 n)
  have t := V.vleftUnitor_comp h g g' m n
  have e : (V.sideν F g g' (𝟙_ A.Obj) (𝟙_ A.Obj)).hom ≫
      (V.side F (g.trans g')).map (λ_ (𝟙_ A.Obj)).hom ≫ (V.sideε F (g.trans g')).inv =
        (V.row i i le_rfl).mulHom g g' (V.sideε F g).inv (V.sideε F g').inv ≫
          ((V.vpoint i).compIso g g').hom := by
    rw [← cancel_mono (V.sideε F (g.trans g')).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Category.assoc, ← V.side_unit F g g',
      Collage.mulHom_comp_assoc, Iso.inv_hom_id, Iso.inv_hom_id, Collage.mulHom_id,
      Category.id_comp]
  rw [← Collage.mulHom_comp, ← t, e, reassoc_of% n₁, CollageProduct.map_comp_assoc,
    Collage.mulHom_id, Category.comp_id]

/-- The unit of the action over a point. -/
theorem leftUnitAct_unit (p : Q) :
    ((V.vprod le_rfl h).unitIso p).hom ≫
        (V.vprod le_rfl h).map le_rfl
            (((V.vpoint i).unitIso p).hom ≫ (V.sideε F (le_refl p)).hom) (𝟙 _) ≫
          (V.vprod le_rfl h).map le_rfl (V.sideε F (le_refl p)).inv (𝟙 _) ≫
            (V.vleftUnitor h (le_refl p)).hom.app ((V.row i j h).unit p) = 𝟙 _ := by
  rw [CollageProduct.map_comp_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Category.comp_id]
  exact V.vleftUnitor_unit h p

/-- The action on the left. -/
def leftSideAction : SideAction (V.row i j h) A.Obj :=
  SideAction.ofProduct (V.leftProduct F h) (V.leftUnitAct F h)
    (fun {p q r} g g' m n ↦ by
      refine Eq.trans ?_ ((V.leftUnitAct_comp F h g g' m n).trans ?_)
      · exact (Category.assoc _ _ _).trans (congrArg
          (((V.vprod le_rfl h).interchange g g' ((V.side F g).obj (𝟙_ A.Obj)) m
            ((V.side F g').obj (𝟙_ A.Obj)) n).hom ≫ ·)
          (collageProduct_map_three _ _ _ _ _ _ _))
      · refine congrArg₂ (fun u v ↦ (V.row i j h).mulHom g g' u v) ?_ ?_ <;>
          exact congrArg (· ≫ _) ((V.vprod le_rfl h).map_app _ _ _).symm)
    fun p ↦ by
      refine (Iso.comp_hom_eq_id ((V.leftUnitAct F h (le_refl p)).app _)).1 ?_
      refine Eq.trans ?_ (V.leftUnitAct_unit F h p)
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      refine congrArg₂ (· ≫ ·) ?_ (congrArg (· ≫ _) ((V.vprod le_rfl h).map_app _ _ _))
      exact congrArg (fun u ↦ (V.vprod le_rfl h).map le_rfl u (𝟙 _)) (V.side_point F p).symm

/-- Acting twice on the left is acting by the tensor product. -/
def leftTwice {p q : Q} (g : p ≤ q) (x y : A.Obj) (m : (V.row i j h).Cell p q g) :
    (V.vprod le_rfl h).obj g ((V.side F g).obj x)
        ((V.vprod le_rfl h).obj g ((V.side F g).obj y) m) ≅
      (V.vprod le_rfl h).obj g ((V.side F g).obj (x ⊗ y)) m :=
  (V.vassoc le_rfl le_rfl h g ((V.side F g).obj x) ((V.side F g).obj y) m).symm ≪≫
    (V.vprod le_rfl h).mapIso g (V.sideμ F g x y) (Iso.refl m)

/-- The comparison of two actions in turn is natural. -/
theorem leftTwice_naturality {p q : Q} (g : p ≤ q) {x x' y y' : A.Obj} (f : x ⟶ x') (f' : y ⟶ y')
    {m m' : (V.row i j h).Cell p q g} (φ : m ⟶ m') :
    (V.vprod le_rfl h).map g ((V.side F g).map f)
          ((V.vprod le_rfl h).map g ((V.side F g).map f') φ) ≫
        (V.leftTwice F h g x' y' m').hom =
      (V.leftTwice F h g x y m).hom ≫
        (V.vprod le_rfl h).map g ((V.side F g).map (f ⊗ₘ f')) φ := by
  have a : (V.vprod le_rfl h).map g
        ((V.vprod (le_refl i) (le_refl i)).map g ((V.side F g).map f) ((V.side F g).map f')) φ ≫
          (V.vassoc le_rfl le_rfl h g _ _ m').hom =
      (V.vassoc le_rfl le_rfl h g _ _ m).hom ≫ (V.vprod le_rfl h).map g ((V.side F g).map f)
          ((V.vprod le_rfl h).map g ((V.side F g).map f') φ) :=
    (V.col p q g).assoc_naturality le_rfl le_rfl h ((V.side F g).map f) ((V.side F g).map f') φ
  have b : (V.vprod (le_refl i) (le_refl i)).map g ((V.side F g).map f) ((V.side F g).map f') ≫
      (V.sideμ F g x' y').hom = (V.sideμ F g x y).hom ≫ (V.side F g).map (f ⊗ₘ f') := by
    rw [tensorHom_def]
    exact F.vμ_naturality (p := 0) (q := 0) (r := 0) le_rfl le_rfl g f f'
  simp only [leftTwice, Iso.trans_hom, Iso.symm_hom, Category.assoc, CollageProduct.mapIso_hom,
    Iso.refl_hom, CollageProduct.map_comp]
  rw [Iso.eq_inv_comp, ← reassoc_of% a, Iso.hom_inv_id_assoc, CollageProduct.map_comp,
    Category.id_comp, Category.comp_id, b]

/-- Acting twice respects composites, the middle factors being exchanged by the braiding. -/
theorem leftTwice_exchange {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (x x' y y' : A.Obj)
    (m : (V.row i j h).Cell p q g) (n : (V.row i j h).Cell q r g') :
    (((V.vprod le_rfl h).interchange g g' ((V.side F g).obj x)
            ((V.vprod le_rfl h).obj g ((V.side F g).obj x') m) ((V.side F g').obj y)
            ((V.vprod le_rfl h).obj g' ((V.side F g').obj y') n)).hom ≫
        (V.vprod le_rfl h).map (g.trans g') (V.sideν F g g' x y).hom (𝟙 _)) ≫
      (V.vprod le_rfl h).map (g.trans g') ((V.side F (g.trans g')).map (𝟙 (x ⊗ y)))
          (((V.vprod le_rfl h).interchange g g' ((V.side F g).obj x') m
                ((V.side F g').obj y') n).hom ≫
            (V.vprod le_rfl h).map (g.trans g') (V.sideν F g g' x' y').hom (𝟙 _)) ≫
        (V.leftTwice F h (g.trans g') (x ⊗ y) (x' ⊗ y') ((V.row i j h).mul g g' m n)).hom ≫
          (V.vprod le_rfl h).map (g.trans g')
            ((V.side F (g.trans g')).map (midSwap x (β_ y x').hom y')) (𝟙 _) =
      (V.row i j h).mulHom g g' (V.leftTwice F h g x x' m).hom (V.leftTwice F h g' y y' n).hom ≫
        ((V.vprod le_rfl h).interchange g g' ((V.side F g).obj (x ⊗ x')) m
              ((V.side F g').obj (y ⊗ y')) n).hom ≫
          (V.vprod le_rfl h).map (g.trans g') (V.sideν F g g' (x ⊗ x') (y ⊗ y')).hom (𝟙 _) := by
  have va := V.vassoc_comp (le_refl i) (le_refl i) h g g' ((V.side F g).obj x)
    ((V.side F g).obj x') m ((V.side F g').obj y) ((V.side F g').obj y') n
  have a : (V.vprod le_rfl h).map (g.trans g')
        ((V.vprod (le_refl i) (le_refl i)).map (g.trans g') (V.sideν F g g' x y).hom
          (V.sideν F g g' x' y').hom) (𝟙 ((V.row i j h).mul g g' m n)) ≫
          (V.vassoc le_rfl le_rfl h (g.trans g') _ _ _).hom =
      (V.vassoc le_rfl le_rfl h (g.trans g') _ _ _).hom ≫
        (V.vprod le_rfl h).map (g.trans g') (V.sideν F g g' x y).hom
          ((V.vprod le_rfl h).map (g.trans g') (V.sideν F g g' x' y').hom (𝟙 _)) :=
    (V.col p r (g.trans g')).assoc_naturality le_rfl le_rfl h (V.sideν F g g' x y).hom
      (V.sideν F g g' x' y').hom (𝟙 ((V.row i j h).mul g g' m n))
  have n₁ := (V.vprod le_rfl h).interchange_naturality g g' (V.sideμ F g x x').hom (𝟙 m)
    (V.sideμ F g' y y').hom (𝟙 n)
  simp only [leftTwice, Iso.trans_hom, Iso.symm_hom, CollageProduct.mapIso_hom,
    Iso.refl_hom, CategoryTheory.Functor.map_id, midSwap_braiding]
  rw [← cancel_epi ((V.row i j h).mulIso g g'
    (V.vassoc le_rfl le_rfl h g ((V.side F g).obj x) ((V.side F g).obj x') m)
    (V.vassoc le_rfl le_rfl h g' ((V.side F g').obj y) ((V.side F g').obj y') n)).hom,
    Collage.mulIso_hom]
  simp only [Category.assoc, Collage.mulHom_comp_assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% n₁, CollageProduct.map_comp, CollageProduct.map_comp_assoc, Category.comp_id,
    Category.id_comp]
  rw [show (V.vprod le_rfl h).map (g.trans g') (V.sideν F g g' x y).hom
      (((V.vprod le_rfl h).interchange g g' ((V.side F g).obj x') m
            ((V.side F g').obj y') n).hom ≫
          (V.vprod le_rfl h).map (g.trans g') (V.sideν F g g' x' y').hom (𝟙 _)) =
      (V.vprod le_rfl h).map (g.trans g') (𝟙 _)
          ((V.vprod le_rfl h).interchange g g' ((V.side F g).obj x') m
            ((V.side F g').obj y') n).hom ≫
        (V.vprod le_rfl h).map (g.trans g') (V.sideν F g g' x y).hom
          ((V.vprod le_rfl h).map (g.trans g') (V.sideν F g g' x' y').hom (𝟙 _)) by
    rw [CollageProduct.map_comp, Category.id_comp]]
  rw [Category.assoc, ← reassoc_of% va, ← reassoc_of% a]
  simp only [Iso.hom_inv_id_assoc, CollageProduct.map_comp, Category.comp_id, Collage.mulHom_id]
  rw [V.side_exchange F g g' x x' y y']

/-- Acting last by the unit. -/
theorem leftTwice_unit_left {p q : Q} (g : p ≤ q) (y : A.Obj) (m : (V.row i j h).Cell p q g) :
    (V.leftTwice F h g (𝟙_ A.Obj) y m).hom ≫
        (V.vprod le_rfl h).map g ((V.side F g).map (λ_ y).hom) (𝟙 m) =
      (V.vprod le_rfl h).map g (V.sideε F g).inv (𝟙 _) ≫
        (V.vleftUnitor h g).hom.app ((V.vprod le_rfl h).obj g ((V.side F g).obj y) m) := by
  have b : (V.vprod (le_refl i) (le_refl i)).map g (V.sideε F g).hom (𝟙 ((V.side F g).obj y)) ≫
      (V.sideμ F g (𝟙_ A.Obj) y).hom ≫ (V.side F g).map (λ_ y).hom =
        (V.vleftUnitor le_rfl g).hom.app ((V.side F g).obj y) := by
    rw [← CollageProduct.map_app]
    exact F.vμ_lu (p := 0) (q := 0) (le_refl (0 : Fin 1)) g y
  have a : (V.vprod le_rfl h).map g
        ((V.vprod (le_refl i) (le_refl i)).map g (V.sideε F g).hom (𝟙 ((V.side F g).obj y)))
          (𝟙 m) ≫ (V.vassoc le_rfl le_rfl h g _ _ m).hom =
      (V.vassoc le_rfl le_rfl h g _ _ m).hom ≫
        (V.vprod le_rfl h).map g (V.sideε F g).hom ((V.vprod le_rfl h).map g (𝟙 _) (𝟙 m)) :=
    (V.col p q g).assoc_naturality le_rfl le_rfl h (V.sideε F g).hom (𝟙 ((V.side F g).obj y)) (𝟙 m)
  have l : (V.vassoc le_rfl le_rfl h g ((V.vpoint i).cell p q g) ((V.side F g).obj y) m).hom ≫
      (V.vleftUnitor h g).hom.app ((V.vprod le_rfl h).obj g ((V.side F g).obj y) m) =
        (V.vprod le_rfl h).map g ((V.vleftUnitor le_rfl g).hom.app ((V.side F g).obj y)) (𝟙 m) :=
    ((V.col p q g).assoc_lu le_rfl h ((V.side F g).obj y) m).trans
      ((V.vprod le_rfl h).map_app g _ m)
  simp only [leftTwice, Iso.trans_hom, Iso.symm_hom, CollageProduct.mapIso_hom, Iso.refl_hom,
    Category.assoc, CollageProduct.map_comp, Category.comp_id]
  rw [Iso.inv_comp_eq, ← cancel_epi ((V.vprod le_rfl h).mapIso g
    ((V.vprod (le_refl i) (le_refl i)).mapIso g (V.sideε F g) (Iso.refl ((V.side F g).obj y)))
    (Iso.refl m)).hom]
  simp only [CollageProduct.mapIso_hom, Iso.refl_hom]
  rw [
    CollageProduct.map_comp, Category.comp_id, b, ← l, reassoc_of% a]
  simp [CollageProduct.map_comp_assoc]

/-- Acting first by the unit. -/
theorem leftTwice_unit_right {p q : Q} (g : p ≤ q) (x : A.Obj) (m : (V.row i j h).Cell p q g) :
    (V.leftTwice F h g x (𝟙_ A.Obj) m).hom ≫
        (V.vprod le_rfl h).map g ((V.side F g).map (ρ_ x).hom) (𝟙 m) =
      (V.vprod le_rfl h).map g (𝟙 ((V.side F g).obj x))
        ((V.vprod le_rfl h).map g (V.sideε F g).inv (𝟙 m) ≫
          (V.vleftUnitor h g).hom.app m) := by
  have b : (V.vprod (le_refl i) (le_refl i)).map g (𝟙 ((V.side F g).obj x)) (V.sideε F g).hom ≫
      (V.sideμ F g x (𝟙_ A.Obj)).hom ≫ (V.side F g).map (ρ_ x).hom =
        (V.vrightUnitor le_rfl g).hom.app ((V.side F g).obj x) := by
    refine Eq.trans (congrArg (· ≫ _) ?_) (F.vμ_ru (p := 0) (q := 0) (le_refl (0 : Fin 1)) g x)
    simp [bimap]
    rfl
  have a : (V.vprod le_rfl h).map g
        ((V.vprod (le_refl i) (le_refl i)).map g (𝟙 ((V.side F g).obj x)) (V.sideε F g).hom)
          (𝟙 m) ≫ (V.vassoc le_rfl le_rfl h g _ _ m).hom =
      (V.vassoc le_rfl le_rfl h g _ _ m).hom ≫
        (V.vprod le_rfl h).map g (𝟙 _) ((V.vprod le_rfl h).map g (V.sideε F g).hom (𝟙 m)) :=
    (V.col p q g).assoc_naturality le_rfl le_rfl h (𝟙 ((V.side F g).obj x)) (V.sideε F g).hom (𝟙 m)
  have t : (V.vassoc le_rfl le_rfl h g ((V.side F g).obj x) ((V.vpoint i).cell p q g) m).hom ≫
      (V.vprod le_rfl h).map g (𝟙 ((V.side F g).obj x)) ((V.vleftUnitor h g).hom.app m) =
        (V.vprod le_rfl h).map g ((V.vrightUnitor le_rfl g).hom.app ((V.side F g).obj x))
          (𝟙 m) := by
    refine Eq.trans ?_ ((V.vtriangle le_rfl h g ((V.side F g).obj x) m).trans
      ((V.vprod le_rfl h).map_app g _ m))
    simp [bimap]
  simp only [leftTwice, Iso.trans_hom, Iso.symm_hom, CollageProduct.mapIso_hom, Iso.refl_hom,
    Category.assoc, CollageProduct.map_comp, Category.comp_id]
  rw [Iso.inv_comp_eq, ← cancel_epi ((V.vprod le_rfl h).mapIso g
    ((V.vprod (le_refl i) (le_refl i)).mapIso g (Iso.refl ((V.side F g).obj x)) (V.sideε F g))
    (Iso.refl m)).hom]
  simp only [CollageProduct.mapIso_hom, Iso.refl_hom]
  rw [
    CollageProduct.map_comp, Category.comp_id, b, ← t, reassoc_of% a]
  simp [CollageProduct.map_comp, CollageProduct.map_comp_assoc]

/-- The action on the left is multiplicative for the braiding. -/
def leftSideMul : (V.leftSideAction F h).Mul fun a a' ↦ β_ a a' where
  κ g x y m := V.leftTwice F h g x y m
  κ_naturality g _ _ _ _ f f' _ _ φ := V.leftTwice_naturality F h g f f' φ
  κ_Φ g g' x x' y y' m n := V.leftTwice_exchange F h g g' x x' y y' m n
  κ_unit_left g y m :=
    (V.leftTwice_unit_left F h g y m).trans
      (congrArg (· ≫ _) ((V.vprod le_rfl h).map_app _ _ _).symm)
  κ_unit_right g x m :=
    (V.leftTwice_unit_right F h g x m).trans
      (congrArg₂ (fun u v ↦ (V.vprod le_rfl h).map g u v) ((V.side F g).map_id x).symm
        (congrArg (· ≫ _) ((V.vprod le_rfl h).map_app _ _ _).symm))

end Plane

end BraidedDualizability.BrTensModel

end
