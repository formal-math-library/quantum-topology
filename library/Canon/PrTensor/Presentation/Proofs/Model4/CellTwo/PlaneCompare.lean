import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.PlaneRowCompare
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlane
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneHom

/-!
# A plane between two constant planes is that of a centred collage

A plane on an edge and a preorder whose boxes over the two vertices compare with constant planes
of braided categories is compared with the plane of the centred collage of these categories on
its middle column, by the given morphisms on the vertices and the identity in the middle.

## Main definitions

* `BraidedDualizability.BrTensModel.Plane.comparePlane`: this morphism.

## Main results

* `BraidedDualizability.BrTensModel.Plane.comparePlane_isEquivalence`: its boxes are equivalences.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

/-- An isomorphism read backwards in a composite of four. -/
theorem inv_comp_eq_of_comp_eq {C : Type*} [Category C] {a b c d : C} {L : a ≅ b} {M : b ≅ c}
    {N : c ≅ d} {K : a ≅ d} (w : L.hom ≫ M.hom ≫ N.hom = K.hom) :
    K.inv ≫ L.hom = N.inv ≫ M.inv := by
  rw [Iso.inv_comp_eq, ← w]
  simp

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
  (h : (0 : Fin 2) ≤ 1)

/-- Composition along the preorder of the middle column commutes with acting on the left. -/
theorem compare_exchange_left {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (x y : A.Obj)
    (m : (V.row 0 1 h).Cell p q g) (n : (V.row 0 1 h).Cell q r g') :
    ((V.vprod le_rfl h).interchange g g' ((V.side F g).obj x) m ((V.side F g').obj y) n).inv ≫
        (V.row 0 1 h).mulHom g g' ((V.leftSideAction F h).σ g x m).inv
          ((V.leftSideAction F h).σ g' y n).inv =
      (V.vprod le_rfl h).map (g.trans g') (V.sideν F g g' x y).hom (𝟙 _) ≫
        ((V.leftSideAction F h).σ (g.trans g') (x ⊗ y) ((V.row 0 1 h).mul g g' m n)).inv ≫
          ((V.centredCollage F G h).left.leftExchange g g' x y m n).hom := by
  let S := V.leftSideAction F h
  have hS : ∀ p, IsCocontinuousLinear k ((V.leftSideAction F h).at₀ p) :=
    fun p ↦ (V.leftProduct F h).cocontinuous_right p p le_rfl _
  have w := inv_comp_eq_of_comp_eq (L := (V.centredCollage F G h).left.leftExchange g g' x y m n)
    (M := (V.row 0 1 h).mulIso g g' (S.σ g x m) (S.σ g' y n)) (N := S.Φ g g' x m y n)
    (K := S.σ (g.trans g') (x ⊗ y) ((V.row 0 1 h).mul g g' m n))
    ((V.leftSideMul F h).system_leftExchange (braiding_unit_unit A.Obj) hS
      g g' x y m n)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) w).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (Category.id_comp _).symm.trans (congrArg (· ≫ _) ?_)
  exact ((V.vprod le_rfl h).mapIso (g.trans g') (V.sideν F g g' x y)
    (Iso.refl ((V.row 0 1 h).mul g g' m n))).hom_inv_id.symm

/-- Composition along the preorder of the middle column commutes with acting on the right. -/
theorem compare_exchange_right {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (m : (V.row 0 1 h).Cell p q g)
    (n : (V.row 0 1 h).Cell q r g') (x y : A'.Obj) :
    ((V.vprod h le_rfl).interchange g g' m ((V.side G g).obj x) n ((V.side G g').obj y)).inv ≫
        (V.row 0 1 h).mulHom g g' ((V.rightSideAction G h).σ' g x m).inv
          ((V.rightSideAction G h).σ' g' y n).inv =
      (V.vprod h le_rfl).map (g.trans g') (𝟙 _) (V.sideν G g g' x y).hom ≫
        ((V.rightSideAction G h).σ' (g.trans g') (x ⊗ y) ((V.row 0 1 h).mul g g' m n)).inv ≫
          ((V.centredCollage F G h).right.rightExchange g g' m n x y).hom := by
  let S := V.rightSideAction G h
  have hS : ∀ p, IsCocontinuousLinear k ((V.rightSideAction G h).at₀ p) :=
    fun p ↦ (V.rightProduct G h).cocontinuous_right p p le_rfl _
  have w := inv_comp_eq_of_comp_eq (L := (V.centredCollage F G h).right.rightExchange g g' m n x y)
    (M := (V.row 0 1 h).mulIso g g' (S.σ' g x m) (S.σ' g' y n)) (N := S.Φ g g' x m y n)
    (K := S.σ' (g.trans g') (x ⊗ y) ((V.row 0 1 h).mul g g' m n))
    ((V.rightSideMul G h).system_rightExchange
      ((Iso.inv_eq_inv (β_ _ _) (Iso.refl _)).2 (braiding_unit_unit A'.Obj)) hS
      g g' x y m n)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) w).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (Category.id_comp _).symm.trans (congrArg (· ≫ _) ?_)
  refine ((V.vprod h le_rfl).mapIso (g.trans g') (Iso.refl ((V.row 0 1 h).mul g g' m n))
    (V.sideν G g g' x y)).hom_inv_id.symm.trans ?_
  exact congrArg (_ ≫ ·) (collageProduct_flip_map (V.vprod h le_rfl) _ _ _).symm

/-- The unit of the middle column is acted on trivially from the left. -/
theorem compare_unit_left (p : Q) :
    ((V.vprod (le_refl 0) h).unitIso p).inv =
      (V.vprod le_rfl h).map le_rfl ((V.sideHom F).ε p).hom (𝟙 ((V.row 0 1 h).unit p)) ≫
        ((V.leftSideAction F h).σ le_rfl (𝟙_ A.Obj) ((V.row 0 1 h).unit p)).inv ≫
          (V.row 0 1 h).mulRight le_rfl le_rfl ((V.leftSideAction F h).ε p).inv _ ≫
            ((V.row 0 1 h).lu le_rfl ((V.row 0 1 h).unit p)).hom := by
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (SideAction.σ_inv_unit (S := V.leftSideAction F h)
    (le_refl p) ((V.row 0 1 h).unit p))).symm
  refine (Iso.inv_comp_eq ((V.vprod le_rfl h).unitIso p)).2 (V.leftUnitAct_unit F h p).symm |>
    (Category.comp_id _).symm.trans |>.trans ?_
  refine congrArg₂ (· ≫ ·) ?_ (congrArg (· ≫ _) ((V.vprod le_rfl h).map_app _ _ _).symm)
  exact congrArg (fun u ↦ (V.vprod le_rfl h).map le_rfl u (𝟙 _)) (V.side_point F p)

/-- The unit of the middle column is acted on trivially from the right. -/
theorem compare_unit_right (p : Q) :
    ((V.vprod h (le_refl 1)).unitIso p).inv =
      (V.vprod h le_rfl).map le_rfl (𝟙 ((V.row 0 1 h).unit p)) ((V.sideHom G).ε p).hom ≫
        ((V.rightSideAction G h).σ' le_rfl (𝟙_ A'.Obj) ((V.row 0 1 h).unit p)).inv ≫
          (V.row 0 1 h).mulLeft le_rfl le_rfl _ ((V.rightSideAction G h).ε p).inv ≫
            ((V.row 0 1 h).ru le_rfl ((V.row 0 1 h).unit p)).hom := by
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (SideAction.σ'_inv_unit (S := V.rightSideAction G h)
    (le_refl p) ((V.row 0 1 h).unit p))).symm
  refine (Iso.inv_comp_eq ((V.vprod h le_rfl).unitIso p)).2 (V.rightUnitAct_unit G h p).symm |>
    (Category.comp_id _).symm.trans |>.trans ?_
  refine congrArg₂ (· ≫ ·) ?_ (congrArg (· ≫ _) (collageProduct_flip_app _ _ _ _).symm)
  exact congrArg (fun u ↦ (V.vprod h le_rfl).map le_rfl (𝟙 _) u) (V.side_point G p)

/-- The comparison of compositions along the preorder. -/
def compareν {p q r : Q} (g : p ≤ q) (g' : q ≤ r) : ∀ {i j : Fin 2} (e : i ≤ j)
    (X : ((V.centredCollage F G h).row p q g).Cell i j e)
    (Y : ((V.centredCollage F G h).row q r g').Cell i j e),
    (V.row i j e).mul g g' ((V.compareFunctor F G h g i j e).obj X)
        ((V.compareFunctor F G h g' i j e).obj Y) ≅
      (V.compareFunctor F G h (g.trans g') i j e).obj
        ((((V.centredCollage F G h).prodFunctor g g' i j e).obj X).obj Y) :=
  fun {i j} e ↦ match i, j, e with
  | 0, 0, _ => fun X Y ↦ (V.sideν F g g' X Y :)
  | 0, 1, _ => fun _ _ ↦ Iso.refl _
  | 1, 0, e => absurd e (by decide)
  | 1, 1, _ => fun X Y ↦ (V.sideν G g g' X Y :)

/-- The comparison of units along the preorder. -/
def compareδ (p : Q) : ∀ {i j : Fin 2} (e : i ≤ j), (V.row i j e).unit p ≅
    (V.compareFunctor F G h (le_refl p) i j e).obj ((V.centredCollage F G h).pointCell p i j e) :=
  fun {i j} e ↦ match i, j, e with
  | 0, 0, _ => (V.sideHom F).ε p
  | 0, 1, _ => Iso.refl _
  | 1, 0, e => absurd e (by decide)
  | 1, 1, _ => (V.sideHom G).ε p

/-- The plane of the centred collage of the sides compares with the plane. -/
def comparePlane : PlaneHom (V.centredCollage F G h).toPlane V.transpose where
  row p q g := V.compareRow F G h g
  vμ g g' _ _ e X Y := V.compareν F G h g g' e X Y
  vε p _ _ e := V.compareδ F G h p e
  vequiv p i j e := by
    fin_cases i <;> fin_cases j <;> (try exact absurd e (by decide))
    exacts [F.vequiv 0 p p le_rfl,
      inferInstanceAs (𝟭 ((V.row 0 1 h).Cell p p le_rfl)).IsEquivalence, G.vequiv 0 p p le_rfl]
  vμ_naturality_left g g' i j e := by
    fin_cases i <;> fin_cases j <;> (try exact absurd e (by decide))
    exacts [(V.sideHom F).μ_naturality_left g g',
      (CollageHom.id (V.row 0 1 h)).μ_naturality_left g g',
      (V.sideHom G).μ_naturality_left g g']
  vμ_naturality_right g g' i j e := by
    fin_cases i <;> fin_cases j <;> (try exact absurd e (by decide))
    exacts [(V.sideHom F).μ_naturality_right g g',
      (CollageHom.id (V.row 0 1 h)).μ_naturality_right g g',
      (V.sideHom G).μ_naturality_right g g']
  vμ_comp {p q r} g g' {i j l} e e' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd e (by decide)) <;>
      fin_cases l <;> (try exact absurd e' (by decide))
    · exact F.transpose.vμ_comp (i := 0) (j := 0) (l := 0) g g' le_rfl le_rfl
    · intro x y m n
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans
        (V.compare_exchange_left F G h g g' x y m n)
    · intro m n x y
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans
        (V.compare_exchange_right F G h g g' m n x y)
    · exact G.transpose.vμ_comp (i := 0) (j := 0) (l := 0) g g' le_rfl le_rfl
  vμ_unit g g' i := by
    fin_cases i
    exacts [F.transpose.vμ_unit g g' 0, G.transpose.vμ_unit g g' 0]
  vε_comp p {i j l} e e' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd e (by decide)) <;>
      fin_cases l <;> (try exact absurd e' (by decide))
    · exact F.transpose.vε_comp p (i := 0) (j := 0) (l := 0) le_rfl le_rfl
    · exact (Category.comp_id _).trans (V.compare_unit_left F h p)
    · exact (Category.comp_id _).trans (V.compare_unit_right G h p)
    · exact G.transpose.vε_comp p (i := 0) (j := 0) (l := 0) le_rfl le_rfl
  vε_unit p i := by
    fin_cases i
    exacts [F.transpose.vε_unit p 0, G.transpose.vε_unit p 0]
  vμ_assoc g g' g'' i j e := by
    fin_cases i <;> fin_cases j <;> (try exact absurd e (by decide))
    exacts [(V.sideHom F).μ_assoc g g' g'', (CollageHom.id (V.row 0 1 h)).μ_assoc g g' g'',
      (V.sideHom G).μ_assoc g g' g'']
  vμ_lu g i j e := by
    fin_cases i <;> fin_cases j <;> (try exact absurd e (by decide))
    exacts [(V.sideHom F).μ_lu g, (CollageHom.id (V.row 0 1 h)).μ_lu g, (V.sideHom G).μ_lu g]
  vμ_ru g i j e := by
    fin_cases i <;> fin_cases j <;> (try exact absurd e (by decide))
    exacts [(V.sideHom F).μ_ru g, (CollageHom.id (V.row 0 1 h)).μ_ru g, (V.sideHom G).μ_ru g]

/-- Every box of the comparison is an equivalence. -/
theorem comparePlane_isEquivalence {p q : Q} (g : p ≤ q) {i j : Fin 2} (e : i ≤ j) :
    ((V.comparePlane F G h).box g e).IsEquivalence := by
  fin_cases i <;> fin_cases j <;> (try exact absurd e (by decide))
  exacts [F.vequiv 0 p q g,
    inferInstanceAs (𝟭 ((V.row 0 1 h).Cell p q g)).IsEquivalence, G.vequiv 0 p q g]

end Plane

end BraidedDualizability.BrTensModel

end
