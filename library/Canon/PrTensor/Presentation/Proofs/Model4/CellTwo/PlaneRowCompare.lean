import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.PlaneSideCommute
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SideActionTwice
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredRow

/-!
# The bimodule categories of the centred collage of two sides

A plane with constant planes over the two vertices of an edge gives on each row of the other
preorder the bimodule category of the centred collage of its sides: the functors to the boxes over
the vertices and the identity in the middle are a morphism of collages, through the comparison of
acting with composing with values.

## Main definitions

* `BraidedDualizability.BrTensModel.Plane.compareRow`: this morphism.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace Plane

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (V : Plane k Q (Fin 2))
  (F : PlaneHom (braidedPlane A Q).transpose
    (V.restrict OrderHom.id (OrderHom.const (Fin 1) 0)))
  (G : PlaneHom (braidedPlane A' Q).transpose
    (V.restrict OrderHom.id (OrderHom.const (Fin 1) 1)))
  (h : (0 : Fin 2) ≤ 1) {p q : Q} (g : p ≤ q)

/-- The functors on the boxes of a row: the sides and the identity. -/
def compareFunctor : ∀ (i j : Fin 2) (hij : i ≤ j),
    ((V.centredCollage F G h).row p q g).Cell i j hij ⥤ (V.col p q g).Cell i j hij
  | 0, 0, _ => V.side F g
  | 0, 1, _ => 𝟭 ((V.row 0 1 h).Cell p q g)
  | 1, 0, e => absurd e (by decide)
  | 1, 1, _ => V.side G g

/-- The comparison of compositions: acting is composing with values. -/
def compareμ {i j l : Fin 2} (e : i ≤ j) (e' : j ≤ l)
    (X : ((V.centredCollage F G h).row p q g).Cell i j e)
    (Y : ((V.centredCollage F G h).row p q g).Cell j l e') :
    (V.col p q g).mul e e' ((V.compareFunctor F G h g i j e).obj X)
        ((V.compareFunctor F G h g j l e').obj Y) ≅
      (V.compareFunctor F G h g i l (e.trans e')).obj
        (((V.centredCollage F G h).row p q g).mul e e' X Y) :=
  match i, j, l, e, e', X, Y with
  | 0, 0, 0, _, _, X, Y => V.sideμ F g X Y
  | 0, 0, 1, _, _, X, Y => ((V.leftSideAction F h).σ g X Y).symm
  | 0, 1, 0, _, e', _, _ => absurd e' (by decide)
  | 0, 1, 1, _, _, X, Y => ((V.rightSideAction G h).σ' g Y X).symm
  | 1, 0, _, e, _, _, _ => absurd e (by decide)
  | 1, 1, 0, _, e', _, _ => absurd e' (by decide)
  | 1, 1, 1, _, _, X, Y => V.sideμ G g X Y

/-- The comparison of units: those of the sides. -/
def compareε : ∀ i : Fin 2, (V.col p q g).unit i ≅
    (V.compareFunctor F G h g i i le_rfl).obj (((V.centredCollage F G h).row p q g).unit i)
  | 0 => V.sideε F g
  | 1 => V.sideε G g

/-- Composing with a value on the left is natural in the value. -/
theorem compareμ_left_natural {x x' : A.Obj} (f : x ⟶ x') (m : (V.row 0 1 h).Cell p q g) :
    (((V.vprod le_rfl h).functor p q g).map ((V.side F g).map f)).app m ≫
        ((V.leftSideAction F h).σ g x' m).inv =
      ((V.leftSideAction F h).σ g x m).inv ≫
        (V.row 0 1 h).mulRight le_rfl g (((V.leftSideAction F h).at₀ p).map f) m :=
  (congrArg (· ≫ _) ((V.vprod le_rfl h).map_app g _ m)).trans
    ((SideAction.σ_inv_naturality (S := V.leftSideAction F h) g f (𝟙 m)).trans
      (congrArg (_ ≫ ·) (Collage.mulHom_id_right _ _ _ _ _)))

/-- Composing with a value on the left is natural in the cell. -/
theorem compareμ_left_natural' (x : A.Obj) {m m' : (V.row 0 1 h).Cell p q g} (φ : m ⟶ m') :
    (((V.vprod le_rfl h).functor p q g).obj ((V.side F g).obj x)).map φ ≫
        ((V.leftSideAction F h).σ g x m').inv =
      ((V.leftSideAction F h).σ g x m).inv ≫
        (V.row 0 1 h).mulLeft le_rfl g (((V.leftSideAction F h).at₀ p).obj x) φ := by
  have e : (((V.vprod le_rfl h).functor p q g).obj ((V.side F g).obj x)).map φ =
      (V.leftSideAction F h).map g (𝟙 x) φ :=
    (Transpose.bimap_id_left _ _ φ).symm.trans
      (congrArg (fun u ↦ (V.vprod le_rfl h).map g u φ) ((V.side F g).map_id x).symm)
  refine (congrArg (· ≫ _) e).trans
    ((SideAction.σ_inv_naturality (S := V.leftSideAction F h) g (𝟙 x) φ).trans ?_)
  rw [CategoryTheory.Functor.map_id, Collage.mulHom_id_left]

/-- Composing with a value on the right is natural in the cell. -/
theorem compareμ_right_natural {m m' : (V.row 0 1 h).Cell p q g} (φ : m ⟶ m') (z : A'.Obj) :
    (((V.vprod h le_rfl).functor p q g).map φ).app ((V.side G g).obj z) ≫
        ((V.rightSideAction G h).σ' g z m').inv =
      ((V.rightSideAction G h).σ' g z m).inv ≫
        (V.row 0 1 h).mulRight g le_rfl φ (((V.rightSideAction G h).at₀ q).obj z) := by
  have e : (((V.vprod h le_rfl).functor p q g).map φ).app ((V.side G g).obj z) =
      (V.rightSideAction G h).map g (𝟙 z) φ :=
    ((V.vprod h le_rfl).map_app g φ _).trans
      ((congrArg (fun u ↦ (V.vprod h le_rfl).map g φ u) ((V.side G g).map_id z).symm).trans
        (V.rightSideAction_map G h g (𝟙 z) φ).symm)
  refine (congrArg (· ≫ _) e).trans
    ((SideAction.σ'_inv_naturality (S := V.rightSideAction G h) g (𝟙 z) φ).trans ?_)
  rw [CategoryTheory.Functor.map_id, Collage.mulHom_id_right]

/-- Composing with a value on the right is natural in the value. -/
theorem compareμ_right_natural' (m : (V.row 0 1 h).Cell p q g) {z z' : A'.Obj} (f : z ⟶ z') :
    (((V.vprod h le_rfl).functor p q g).obj m).map ((V.side G g).map f) ≫
        ((V.rightSideAction G h).σ' g z' m).inv =
      ((V.rightSideAction G h).σ' g z m).inv ≫
        (V.row 0 1 h).mulLeft g le_rfl m (((V.rightSideAction G h).at₀ q).map f) := by
  have e : (((V.vprod h le_rfl).functor p q g).obj m).map ((V.side G g).map f) =
      (V.rightSideAction G h).map g f (𝟙 m) :=
    (Transpose.bimap_id_left _ _ _).symm.trans (V.rightSideAction_map G h g f (𝟙 m)).symm
  refine (congrArg (· ≫ _) e).trans
    ((SideAction.σ'_inv_naturality (S := V.rightSideAction G h) g f (𝟙 m)).trans ?_)
  rw [Collage.mulHom_id_left]

/-- Composing with two values on the left is acting twice. -/
theorem compareμ_left_assoc (x y : A.Obj) (m : (V.row 0 1 h).Cell p q g) :
    (((V.vprod le_rfl h).functor p q g).map (V.sideμ F g x y).hom).app m ≫
        ((V.leftSideAction F h).σ g (x ⊗ y) m).inv ≫
          (V.row 0 1 h).mulRight le_rfl g ((V.leftSideAction F h).μ p x y).inv m ≫
            ((V.row 0 1 h).assoc le_rfl le_rfl g _ _ m).hom =
      (V.vassoc le_rfl le_rfl h g ((V.side F g).obj x) ((V.side F g).obj y) m).hom ≫
        (((V.vprod le_rfl h).functor p q g).obj ((V.side F g).obj x)).map
            ((V.leftSideAction F h).σ g y m).inv ≫
          ((V.leftSideAction F h).σ g x
            ((V.row 0 1 h).mul le_rfl g (((V.leftSideAction F h).at₀ p).obj y) m)).inv := by
  have t := (V.leftSideMul F h).σ_inv_assoc (braiding_unit_unit A.Obj) g x y m
  have e : (((V.vprod le_rfl h).functor p q g).map (V.sideμ F g x y).hom).app m ≫
      (V.leftTwice F h g x y m).inv =
        (V.vassoc le_rfl le_rfl h g ((V.side F g).obj x) ((V.side F g).obj y) m).hom := by
    refine (Iso.comp_inv_eq _).2 ?_
    refine Eq.trans ?_ (Iso.hom_inv_id_assoc _ _).symm
    exact (V.vprod le_rfl h).map_app g _ m
  refine (congrArg (_ ≫ ·) t).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e)).trans ?_
  congr 2
  exact (congrArg (fun u ↦ (V.vprod le_rfl h).map g u _) ((V.side F g).map_id x)).trans
    (Transpose.bimap_id_left _ _ _)

/-- Composing with a value on either side is acting twice. -/
theorem compareμ_middle_assoc (x : A.Obj) (m : (V.row 0 1 h).Cell p q g) (z : A'.Obj) :
    (((V.vprod h le_rfl).functor p q g).map ((V.leftSideAction F h).σ g x m).inv).app
          ((V.side G g).obj z) ≫
        ((V.rightSideAction G h).σ' g z
          ((V.row 0 1 h).mul le_rfl g (((V.leftSideAction F h).at₀ p).obj x) m)).inv ≫
          ((V.row 0 1 h).assoc le_rfl g le_rfl _ m _).hom =
      (V.vassoc le_rfl h le_rfl g ((V.side F g).obj x) m ((V.side G g).obj z)).hom ≫
        (((V.vprod le_rfl h).functor p q g).obj ((V.side F g).obj x)).map
            ((V.rightSideAction G h).σ' g z m).inv ≫
          ((V.leftSideAction F h).σ g x
            ((V.row 0 1 h).mul g le_rfl m (((V.rightSideAction G h).at₀ q).obj z))).inv := by
  refine Eq.trans (congrArg (· ≫ _) ?_) (((V.sideCommute F G h).σ_inv_σ'_inv g x z m).trans ?_)
  · exact ((V.vprod h le_rfl).map_app g _ _).trans
      ((congrArg (fun u ↦ (V.vprod h le_rfl).map g _ u) ((V.side G g).map_id z).symm).trans
        (V.rightSideAction_map G h g (𝟙 z) _).symm)
  · congr 2
    exact (congrArg (fun u ↦ (V.vprod le_rfl h).map g u _) ((V.side F g).map_id x)).trans
      (Transpose.bimap_id_left _ _ _)

/-- Composing with two values on the right is acting twice. -/
theorem compareμ_right_assoc (m : (V.row 0 1 h).Cell p q g) (y x : A'.Obj) :
    (((V.vprod h le_rfl).functor p q g).map ((V.rightSideAction G h).σ' g y m).inv).app
          ((V.side G g).obj x) ≫
        ((V.rightSideAction G h).σ' g x
          ((V.row 0 1 h).mul g le_rfl m (((V.rightSideAction G h).at₀ q).obj y))).inv ≫
          ((V.row 0 1 h).assoc g le_rfl le_rfl m _ _).hom ≫
            (V.row 0 1 h).mulLeft g le_rfl m ((V.rightSideAction G h).μ q y x).hom =
      (V.vassoc h le_rfl le_rfl g m ((V.side G g).obj y) ((V.side G g).obj x)).hom ≫
        (((V.vprod h le_rfl).functor p q g).obj m).map (V.sideμ G g y x).hom ≫
          ((V.rightSideAction G h).σ' g (y ⊗ x) m).inv := by
  refine Eq.trans (congrArg (· ≫ _) ?_) (((V.rightSideMul G h).σ'_inv_assoc g x y m).trans ?_)
  · exact ((V.vprod h le_rfl).map_app g _ _).trans
      ((congrArg (fun u ↦ (V.vprod h le_rfl).map g _ u) ((V.side G g).map_id x).symm).trans
        (V.rightSideAction_map G h g (𝟙 x) _).symm)
  · rw [V.rightSideAction_map G h]
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine ((V.vprod h le_rfl).map_comp g _ _ _ _).trans ?_
    refine (congrArg₂ (fun u v ↦ (V.vprod h le_rfl).map g u v) (Category.comp_id _) ?_).trans
      (Transpose.bimap_id_left _ _ _)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (((V.side G g).map_comp _ _).symm.trans
      ((congrArg (V.side G g).map (β_ y x).hom_inv_id).trans ((V.side G g).map_id _)))).trans
        (Category.comp_id _))

/-- The value of the unit on the left is the unit. -/
theorem compareμ_left_unit (m : (V.row 0 1 h).Cell p q g) :
    (((V.vprod le_rfl h).functor p q g).map (V.sideε F g).hom).app m ≫
        ((V.leftSideAction F h).σ g (𝟙_ A.Obj) m).inv ≫
          (V.row 0 1 h).mulRight le_rfl g ((V.leftSideAction F h).ε p).inv m ≫
            ((V.row 0 1 h).lu g m).hom =
      (V.vleftUnitor h g).hom.app m := by
  refine (congrArg (_ ≫ ·) (SideAction.σ_inv_unit (S := V.leftSideAction F h) g m)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
  exact (((V.vprod le_rfl h).functor p q g).mapIso (V.sideε F g)).app m |>.hom_inv_id

/-- The value of the unit on the right is the unit. -/
theorem compareμ_right_unit (m : (V.row 0 1 h).Cell p q g) :
    (((V.vprod h le_rfl).functor p q g).obj m).map (V.sideε G g).hom ≫
        ((V.rightSideAction G h).σ' g (𝟙_ A'.Obj) m).inv ≫
          (V.row 0 1 h).mulLeft g le_rfl m ((V.rightSideAction G h).ε q).inv ≫
            ((V.row 0 1 h).ru g m).hom =
      (V.vrightUnitor h g).hom.app m := by
  refine (congrArg (_ ≫ ·) (SideAction.σ'_inv_unit (S := V.rightSideAction G h) g m)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
  exact ((((V.vprod h le_rfl).functor p q g).obj m).mapIso (V.sideε G g)).hom_inv_id

/-- The rows of the centred collage of the sides compare with the rows of the plane. -/
def compareRow : CollageHom ((V.centredCollage F G h).row p q g) (V.col p q g) where
  app := V.compareFunctor F G h g
  cocontinuous i j e := by
    fin_cases i <;> fin_cases j <;> (try exact absurd e (by decide))
    exacts [(V.sideHom F).cocontinuous p q g,
      (CollageHom.id (V.row 0 1 h)).cocontinuous p q g, (V.sideHom G).cocontinuous p q g]
  isEquivalence i := by
    fin_cases i
    exacts [F.vequiv 0 p q g, G.vequiv 0 p q g]
  μ e e' X Y := V.compareμ F G h g e e' X Y
  ε := V.compareε F G h g
  μ_naturality_left {i j l} e e' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd e (by decide)) <;>
      fin_cases l <;> (try exact absurd e' (by decide))
    · exact fun {X X'} f Y ↦ (F.transpose.row p q g).μ_naturality_left (i := 0) (j := 0) (l := 0)
        le_rfl le_rfl f Y
    · exact fun {X X'} f Y ↦ V.compareμ_left_natural F h g f Y
    · exact fun {X X'} f Y ↦ V.compareμ_right_natural G h g f Y
    · exact fun {X X'} f Y ↦ (G.transpose.row p q g).μ_naturality_left (i := 0) (j := 0) (l := 0)
        le_rfl le_rfl f Y
  μ_naturality_right {i j l} e e' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd e (by decide)) <;>
      fin_cases l <;> (try exact absurd e' (by decide))
    · exact fun X {Y Y'} f ↦ (F.transpose.row p q g).μ_naturality_right (i := 0) (j := 0) (l := 0)
        le_rfl le_rfl X f
    · exact fun X {Y Y'} f ↦ V.compareμ_left_natural' F h g X f
    · exact fun X {Y Y'} f ↦ V.compareμ_right_natural' G h g X f
    · exact fun X {Y Y'} f ↦ (G.transpose.row p q g).μ_naturality_right (i := 0) (j := 0) (l := 0)
        le_rfl le_rfl X f
  μ_assoc {i j l o} e e' e'' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd e (by decide)) <;>
      fin_cases l <;> (try exact absurd e' (by decide)) <;>
      fin_cases o <;> (try exact absurd e'' (by decide))
    · exact (F.transpose.row p q g).μ_assoc (i := 0) (j := 0) (l := 0) (p := 0)
        le_rfl le_rfl le_rfl
    · exact fun x y m ↦ V.compareμ_left_assoc F h g x y m
    · exact fun x m z ↦ V.compareμ_middle_assoc F G h g x m z
    · exact fun m y x ↦ V.compareμ_right_assoc G h g m y x
    · exact (G.transpose.row p q g).μ_assoc (i := 0) (j := 0) (l := 0) (p := 0)
        le_rfl le_rfl le_rfl
  μ_lu {i j} e := by
    fin_cases i <;> fin_cases j <;> (try exact absurd e (by decide))
    · exact (F.transpose.row p q g).μ_lu (i := 0) (j := 0) le_rfl
    · exact fun m ↦ V.compareμ_left_unit F h g m
    · exact (G.transpose.row p q g).μ_lu (i := 0) (j := 0) le_rfl
  μ_ru {i j} e := by
    fin_cases i <;> fin_cases j <;> (try exact absurd e (by decide))
    · exact (F.transpose.row p q g).μ_ru (i := 0) (j := 0) le_rfl
    · exact fun m ↦ V.compareμ_right_unit G h g m
    · exact (G.transpose.row p q g).μ_ru (i := 0) (j := 0) le_rfl

end Plane

end BraidedDualizability.BrTensModel

end
