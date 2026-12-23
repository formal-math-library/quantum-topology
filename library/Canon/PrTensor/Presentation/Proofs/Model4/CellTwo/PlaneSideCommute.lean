import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.PlaneLeftAction
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.PlaneRightAction
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SideActionSystem

/-!
# The row between two constant planes is a centred collage

The actions of constant planes over two points on the row between them commute, by the associator
in the other direction, so the row is a centred collage of the two braided categories.

## Main definitions

* `BraidedDualizability.BrTensModel.Plane.sideCommute`: the actions commute;
* `BraidedDualizability.BrTensModel.Plane.centredCollage`: the centred collage.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace Plane

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (V : Plane k Q P) {i j : P}
  (F : PlaneHom (braidedPlane A Q).transpose
    (V.restrict OrderHom.id (OrderHom.const (Fin 1) i)))
  (G : PlaneHom (braidedPlane A' Q).transpose
    (V.restrict OrderHom.id (OrderHom.const (Fin 1) j)))
  (h : i ≤ j)

/-- The two actions exchanged by the associator in the other direction. -/
abbrev sideSwap {p q : Q} (g : p ≤ q) (x : A.Obj) (z : A'.Obj) (m : (V.row i j h).Cell p q g) :
    (V.vprod h le_rfl).obj g ((V.vprod le_rfl h).obj g ((V.side F g).obj x) m)
        ((V.side G g).obj z) ≅
      (V.vprod le_rfl h).obj g ((V.side F g).obj x)
        ((V.vprod h le_rfl).obj g m ((V.side G g).obj z)) :=
  V.vassoc le_rfl h le_rfl g ((V.side F g).obj x) m ((V.side G g).obj z)

/-- The exchange of the two actions respects composites. -/
theorem sideSwap_exchange {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (x y : A.Obj) (z w : A'.Obj)
    (m : (V.row i j h).Cell p q g) (n : (V.row i j h).Cell q r g') :
    (((V.vprod h le_rfl).interchange g g'
            ((V.vprod le_rfl h).obj g ((V.side F g).obj x) m) ((V.side G g).obj z)
            ((V.vprod le_rfl h).obj g' ((V.side F g').obj y) n) ((V.side G g').obj w)).hom ≫
        (V.vprod h le_rfl).map (g.trans g') (𝟙 _) (V.sideν G g g' z w).hom) ≫
      (V.vprod h le_rfl).map (g.trans g')
          (((V.vprod le_rfl h).interchange g g' ((V.side F g).obj x) m
                ((V.side F g').obj y) n).hom ≫
            (V.vprod le_rfl h).map (g.trans g') (V.sideν F g g' x y).hom (𝟙 _))
          ((V.side G (g.trans g')).map (𝟙 (z ⊗ w))) ≫
        (V.sideSwap F G h (g.trans g') (x ⊗ y) (z ⊗ w) ((V.row i j h).mul g g' m n)).hom =
      (V.row i j h).mulHom g g' (V.sideSwap F G h g x z m).hom (V.sideSwap F G h g' y w n).hom ≫
        (((V.vprod le_rfl h).interchange g g' ((V.side F g).obj x)
              ((V.vprod h le_rfl).obj g m ((V.side G g).obj z)) ((V.side F g').obj y)
              ((V.vprod h le_rfl).obj g' n ((V.side G g').obj w))).hom ≫
            (V.vprod le_rfl h).map (g.trans g') (V.sideν F g g' x y).hom (𝟙 _)) ≫
          (V.vprod le_rfl h).map (g.trans g') ((V.side F (g.trans g')).map (𝟙 (x ⊗ y)))
            (((V.vprod h le_rfl).interchange g g' m ((V.side G g).obj z) n
                  ((V.side G g').obj w)).hom ≫
              (V.vprod h le_rfl).map (g.trans g') (𝟙 _) (V.sideν G g g' z w).hom) := by
  have va := V.vassoc_comp (le_refl i) h (le_refl j) g g' ((V.side F g).obj x) m
    ((V.side G g).obj z) ((V.side F g').obj y) n ((V.side G g').obj w)
  have a : (V.vprod h le_rfl).map (g.trans g')
        ((V.vprod le_rfl h).map (g.trans g') (V.sideν F g g' x y).hom
          (𝟙 ((V.row i j h).mul g g' m n))) (V.sideν G g g' z w).hom ≫
          (V.vassoc le_rfl h le_rfl (g.trans g') _ _ _).hom =
      (V.vassoc le_rfl h le_rfl (g.trans g') _ _ _).hom ≫
        (V.vprod le_rfl h).map (g.trans g') (V.sideν F g g' x y).hom
          ((V.vprod h le_rfl).map (g.trans g') (𝟙 ((V.row i j h).mul g g' m n))
            (V.sideν G g g' z w).hom) :=
    (V.col p r (g.trans g')).assoc_naturality le_rfl h le_rfl (V.sideν F g g' x y).hom
      (𝟙 ((V.row i j h).mul g g' m n)) (V.sideν G g g' z w).hom
  simp only [sideSwap, CategoryTheory.Functor.map_id, Category.assoc]
  rw [CollageProduct.map_comp_assoc, CollageProduct.map_comp, Category.id_comp, Category.comp_id,
    Category.comp_id, Category.id_comp]
  rw [show (V.vprod h le_rfl).map (g.trans g')
        (((V.vprod le_rfl h).interchange g g' ((V.side F g).obj x) m
              ((V.side F g').obj y) n).hom ≫
          (V.vprod le_rfl h).map (g.trans g') (V.sideν F g g' x y).hom (𝟙 _))
        (V.sideν G g g' z w).hom =
      (V.vprod h le_rfl).map (g.trans g')
          ((V.vprod le_rfl h).interchange g g' ((V.side F g).obj x) m
            ((V.side F g').obj y) n).hom (𝟙 _) ≫
        (V.vprod h le_rfl).map (g.trans g')
          ((V.vprod le_rfl h).map (g.trans g') (V.sideν F g g' x y).hom (𝟙 _))
          (V.sideν G g g' z w).hom by
    rw [CollageProduct.map_comp, Category.id_comp]]
  rw [Category.assoc, a, reassoc_of% va, CollageProduct.map_comp, Category.id_comp]

/-- Exchanging with the unit on the left. -/
theorem sideSwap_unit_left {p q : Q} (g : p ≤ q) (z : A'.Obj) (m : (V.row i j h).Cell p q g) :
    (V.sideSwap F G h g (𝟙_ A.Obj) z m).hom ≫
        (V.vprod le_rfl h).map g (V.sideε F g).inv (𝟙 _) ≫
          (V.vleftUnitor h g).hom.app ((V.vprod h le_rfl).obj g m ((V.side G g).obj z)) =
      (V.vprod h le_rfl).map g
        ((V.vprod le_rfl h).map g (V.sideε F g).inv (𝟙 m) ≫ (V.vleftUnitor h g).hom.app m)
        (𝟙 ((V.side G g).obj z)) := by
  have a : (V.vprod h le_rfl).map g ((V.vprod le_rfl h).map g (V.sideε F g).inv (𝟙 m))
        (𝟙 ((V.side G g).obj z)) ≫ (V.vassoc le_rfl h le_rfl g _ m _).hom =
      (V.vassoc le_rfl h le_rfl g _ m _).hom ≫ (V.vprod le_rfl h).map g (V.sideε F g).inv
        ((V.vprod h le_rfl).map g (𝟙 m) (𝟙 ((V.side G g).obj z))) :=
    (V.col p q g).assoc_naturality le_rfl h le_rfl (V.sideε F g).inv (𝟙 m) (𝟙 ((V.side G g).obj z))
  have l : (V.vassoc le_rfl h le_rfl g ((V.vpoint i).cell p q g) m ((V.side G g).obj z)).hom ≫
      (V.vleftUnitor h g).hom.app ((V.vprod h le_rfl).obj g m ((V.side G g).obj z)) =
        (V.vprod h le_rfl).map g ((V.vleftUnitor h g).hom.app m) (𝟙 ((V.side G g).obj z)) :=
    ((V.col p q g).assoc_lu h le_rfl m ((V.side G g).obj z)).trans
      ((V.vprod h le_rfl).map_app g _ _)
  rw [CollageProduct.map_id] at a
  rw [sideSwap, ← reassoc_of% a, l, CollageProduct.map_comp, Category.comp_id]

/-- Exchanging with the unit on the right. -/
theorem sideSwap_unit_right {p q : Q} (g : p ≤ q) (x : A.Obj) (m : (V.row i j h).Cell p q g) :
    (V.sideSwap F G h g x (𝟙_ A'.Obj) m).hom ≫
        (V.vprod le_rfl h).map g (𝟙 ((V.side F g).obj x))
          ((V.vprod h le_rfl).map g (𝟙 m) (V.sideε G g).inv ≫ (V.vrightUnitor h g).hom.app m) =
      (V.vprod h le_rfl).map g (𝟙 _) (V.sideε G g).inv ≫
        (V.vrightUnitor h g).hom.app ((V.vprod le_rfl h).obj g ((V.side F g).obj x) m) := by
  have a : (V.vprod h le_rfl).map g ((V.vprod le_rfl h).map g (𝟙 ((V.side F g).obj x)) (𝟙 m))
        (V.sideε G g).inv ≫ (V.vassoc le_rfl h le_rfl g _ m _).hom =
      (V.vassoc le_rfl h le_rfl g _ m _).hom ≫ (V.vprod le_rfl h).map g (𝟙 ((V.side F g).obj x))
        ((V.vprod h le_rfl).map g (𝟙 m) (V.sideε G g).inv) :=
    (V.col p q g).assoc_naturality le_rfl h le_rfl (𝟙 ((V.side F g).obj x)) (𝟙 m) (V.sideε G g).inv
  have l : (V.vassoc le_rfl h le_rfl g ((V.side F g).obj x) m ((V.vpoint j).cell p q g)).hom ≫
      (V.vprod le_rfl h).map g (𝟙 ((V.side F g).obj x)) ((V.vrightUnitor h g).hom.app m) =
        (V.vrightUnitor h g).hom.app ((V.vprod le_rfl h).obj g ((V.side F g).obj x) m) := by
    refine Eq.trans ?_ ((V.col p q g).assoc_ru le_rfl h ((V.side F g).obj x) m)
    simp [bimap]
    rfl
  rw [CollageProduct.map_id] at a
  rw [← Category.id_comp (𝟙 ((V.side F g).obj x)), ← CollageProduct.map_comp, sideSwap,
    ← reassoc_of% a, l]

/-- The two actions commute. -/
def sideCommute : (V.leftSideAction F h).Commute (V.rightSideAction G h) where
  c g x z m := V.sideSwap F G h g x z m
  c_naturality {p q} g x x' f z z' f' m m' φ := by
    erw [V.rightSideAction_map G h g f', V.rightSideAction_map G h g f']
    exact (V.col p q g).assoc_naturality le_rfl h le_rfl ((V.side F g).map f) φ
      ((V.side G g).map f')
  c_Φ g g' x y z w m n := by
    simp only [rightSideAction_Φ]
    erw [V.rightSideAction_map G h]
    exact V.sideSwap_exchange F G h g g' x y z w m n
  c_unit_left g z m := by
    erw [V.rightSideAction_map G h]
    refine Eq.trans (congrArg (_ ≫ ·) (congrArg (· ≫ _) ((V.vprod le_rfl h).map_app _ _ _)))
      ((V.sideSwap_unit_left F G h g z m).trans ?_)
    exact congrArg₂ (fun u v ↦ (V.vprod h le_rfl).map g u v)
      (congrArg (· ≫ _) ((V.vprod le_rfl h).map_app _ _ _).symm) ((V.side G g).map_id z).symm
  c_unit_right g x m := by
    refine Eq.trans (congrArg (_ ≫ ·) ?_) ((V.sideSwap_unit_right F G h g x m).trans
      (congrArg (· ≫ _) (collageProduct_flip_app _ _ _ _).symm))
    exact congrArg₂ (fun u v ↦ (V.vprod le_rfl h).map g u v) ((V.side F g).map_id x)
      (congrArg (· ≫ _) (collageProduct_flip_app _ _ _ _))

/-- The row between the two constant planes as a centred collage. -/
def centredCollage : CentredCollage k Q A.Obj A'.Obj :=
  CentredCollage.ofActions (V.leftSideMul F h) (V.rightSideMul G h) (V.sideCommute F G h)
    (fun p ↦ (V.leftProduct F h).cocontinuous_right p p le_rfl _)
    fun p ↦ (V.rightProduct G h).cocontinuous_right p p le_rfl _

end Plane

end BraidedDualizability.BrTensModel

end
