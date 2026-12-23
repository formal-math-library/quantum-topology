import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.StrictValues
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridCharts
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridStrings

/-!
# Points of restrictions of grids

The points of the restriction of a grid at a place are the points of the grid at the place of the
composite restriction, compatibly with morphisms of grids and icons.

## Main results

* `BraidedDualizability.BrTensModel.GridPlace.isBaseChange_chartFunctor`: the compatibility.
-/

universe v u

noncomputable section

open CategoryTheory Bicategory

namespace BraidedDualizability.BrTensModel

open TensModel PrTensor ComparisonTheorems.TCPresentation

variable {k : Type u} [Field k]

namespace GridPoint

variable {m n n' m₁ : ℕ} {P Q P₀ Q₀ P' Q' P₁ Q₁ : Type} [Preorder P] [Preorder Q]
  [Preorder P₀] [Preorder Q₀] [Preorder P'] [Preorder Q'] [Preorder P₁] [Preorder Q₁]

/-- The identification of points of restrictions is an identity. -/
theorem recast_heq (M : GridData k m P Q) (φ₀ : ColourMap n m) (f₀ : P₀ →o P) (e₀ : Q₀ →o Q)
    (φ : ColourMap n' n) (f : P' →o P₀) (e : Q' →o Q₀) :
    recast M φ₀ f₀ e₀ φ f e ≍ 𝟭 (GridPoint ((M.pullback φ₀ f₀ e₀).pullback φ f e)) :=
  (HEq.refl (𝟭 (GridPoint (M.pullback (φ.comp φ₀) (f₀.comp f) (e₀.comp e))))).trans
    (congr_arg_heq (fun L => 𝟭 (GridPoint L)) (M.pullback_pullback φ₀ f₀ e₀ φ f e).symm)

section

variable {M₁ M₂ : GridData k n P Q} (h : M₁ = M₂) {R : GridPoint M₁ ⥤ GridPoint M₂}
  (hR : R ≍ 𝟭 (GridPoint M₁)) {C D : Type*} [Category* C] [Category* D]
include h hR

/-- Composites with an identification. -/
theorem comp_heq_self (A : C ⥤ D) (B : D ⥤ GridPoint M₁) : A ⋙ B ⋙ R ≍ A ⋙ B := by
  subst h
  obtain rfl := eq_of_heq hR
  rfl

/-- Transformations composed with an identification. -/
theorem whiskerRight_heq_self {A A' : C ⥤ D} (α : A ⟶ A') (B : D ⥤ GridPoint M₁) :
    Functor.whiskerRight α (B ⋙ R) ≍ Functor.whiskerRight α B := by
  subst h
  obtain rfl := eq_of_heq hR
  rfl

end

section

variable {L M L' M' : GridData k n P₀ Q₀} (hL : L = L') (hM : M = M') (φ : ColourMap n' n)
  (f : P' →o P₀) (e : Q' →o Q₀)
include hL hM

/-- Images and restrictions of points for equal morphisms of grids. -/
theorem push_comp_restrict_heq {F : GridHom L M} {F' : GridHom L' M'} (hF : F ≍ F') :
    push F ⋙ restrict M φ f e ≍ push F' ⋙ restrict M' φ f e := by
  subst hL hM hF
  rfl

/-- Transformations of images and restrictions of points for equal icons. -/
theorem whiskerRight_pushIcon_heq {F G : GridHom L M} {F' G' : GridHom L' M'} (hF : F ≍ F')
    (hG : G ≍ G') {η : F ⟶ G} {η' : F' ⟶ G'} (hη : η ≍ η') :
    Functor.whiskerRight (pushIcon η) (restrict M φ f e) ≍
      Functor.whiskerRight (pushIcon η') (restrict M' φ f e) := by
  subst hL hM hF hG hη
  rfl

end

variable {L M : GridData k m P Q} (φ₀ : ColourMap n m) (f₀ : P₀ →o P) (e₀ : Q₀ →o Q)
  (φ : ColourMap n' n) (f : P' →o P₀) (e : Q' →o Q₀)

/-- The move of points without the identification. -/
theorem moveTo_heq (F : GridHom L M) : moveTo φ₀ f₀ e₀ φ f e F ≍
    push (F.pullback φ₀ f₀ e₀) ⋙ restrict (M.pullback φ₀ f₀ e₀) φ f e :=
  comp_heq_self (M.pullback_pullback φ₀ f₀ e₀ φ f e) (recast_heq M φ₀ f₀ e₀ φ f e) _ _

/-- The transformation of an icon without the identification. -/
theorem moveToMap_heq {F G : GridHom L M} (η : F ⟶ G) : moveToMap φ₀ f₀ e₀ φ f e η ≍
    Functor.whiskerRight (pushIcon ((GridHom.pullbackFunctor φ₀ f₀ e₀).map η))
      (restrict (M.pullback φ₀ f₀ e₀) φ f e) :=
  whiskerRight_heq_self (M.pullback_pullback φ₀ f₀ e₀ φ f e) (recast_heq M φ₀ f₀ e₀ φ f e) _ _

variable (φ₁ : ColourMap m m₁) (f₁ : P →o P₁) (e₁ : Q →o Q₁) {L₁ M₁ : GridData k m₁ P₁ Q₁}

/-- Moves of points of restrictions are moves of points. -/
theorem moveTo_pullback_heq (F : GridHom L₁ M₁) :
    moveTo φ₀ f₀ e₀ φ f e (F.pullback φ₁ f₁ e₁) ≍
      moveTo (φ₀.comp φ₁) (f₁.comp f₀) (e₁.comp e₀) φ f e F :=
  (moveTo_heq φ₀ f₀ e₀ φ f e (F.pullback φ₁ f₁ e₁)).trans
    ((push_comp_restrict_heq (L₁.pullback_pullback φ₁ f₁ e₁ φ₀ f₀ e₀)
      (M₁.pullback_pullback φ₁ f₁ e₁ φ₀ f₀ e₀) φ f e
        (F.heq_pullback_pullback φ₁ f₁ e₁ φ₀ f₀ e₀)).trans
          (moveTo_heq (φ₀.comp φ₁) (f₁.comp f₀) (e₁.comp e₀) φ f e F).symm)

/-- Restrictions of icons are composed. -/
theorem pullbackFunctor_map_heq {F G : GridHom L₁ M₁} (η : F ⟶ G) :
    (GridHom.pullbackFunctor φ₀ f₀ e₀).map ((GridHom.pullbackFunctor φ₁ f₁ e₁).map η) ≍
      (GridHom.pullbackFunctor (φ₀.comp φ₁) (f₁.comp f₀) (e₁.comp e₀)).map η :=
  GridHom.icon_heq (L₁.pullback_pullback φ₁ f₁ e₁ φ₀ f₀ e₀)
    (M₁.pullback_pullback φ₁ f₁ e₁ φ₀ f₀ e₀) (F.heq_pullback_pullback φ₁ f₁ e₁ φ₀ f₀ e₀)
      (G.heq_pullback_pullback φ₁ f₁ e₁ φ₀ f₀ e₀) fun _ _ _ _ _ _ _ _ _ h => by
        cases eq_of_heq h
        exact HEq.rfl

/-- The transformations of restrictions of icons are those of icons. -/
theorem moveToMap_pullback_heq {F G : GridHom L₁ M₁} (η : F ⟶ G) :
    moveToMap φ₀ f₀ e₀ φ f e ((GridHom.pullbackFunctor φ₁ f₁ e₁).map η) ≍
      moveToMap (φ₀.comp φ₁) (f₁.comp f₀) (e₁.comp e₀) φ f e η :=
  (moveToMap_heq φ₀ f₀ e₀ φ f e ((GridHom.pullbackFunctor φ₁ f₁ e₁).map η)).trans
    ((whiskerRight_pushIcon_heq (L₁.pullback_pullback φ₁ f₁ e₁ φ₀ f₀ e₀)
      (M₁.pullback_pullback φ₁ f₁ e₁ φ₀ f₀ e₀) φ f e
        (F.heq_pullback_pullback φ₁ f₁ e₁ φ₀ f₀ e₀) (G.heq_pullback_pullback φ₁ f₁ e₁ φ₀ f₀ e₀)
          (pullbackFunctor_map_heq φ₀ f₀ e₀ φ₁ f₁ e₁ η)).trans
            (moveToMap_heq (φ₀.comp φ₁) (f₁.comp f₀) (e₁.comp e₀) φ f e η).symm)

end GridPoint

section

variable {X X' Y Y' : PrOp2.Chart k} (hX : X = X') (hY : Y = Y')
include hX hY

/-- 1-cells between equal charts are equal if their index maps and their functors are. -/
theorem chartHom_heq {F : X ⟶ Y} {F' : X' ⟶ Y'} (h : F.index ≍ F'.index)
    (h' : F.functor ≍ F'.functor) : F ≍ F' := by
  subst hX hY
  exact heq_of_eq (PrOp2.Chart.hom_ext (eq_of_heq h) (eq_of_heq h'))

/-- 2-cells between equal 1-cells are equal if their transformations are. -/
theorem chartCell_heq {F G : X ⟶ Y} {F' G' : X' ⟶ Y'} (hF : F ≍ F') (hG : G ≍ G') {η : F ⟶ G}
    {η' : F' ⟶ G'} (h : η.natTrans ≍ η'.natTrans) : η ≍ η' := by
  subst hX hY
  exact PrOp2.Chart.hom₂_heq (eq_of_heq hF) (eq_of_heq hG) h

/-- Functors to categories of 1-cells between equal charts are equal if their values are. -/
theorem chartFunctor_heq {E : Type*} [Category* E] {A : E ⥤ (X ⟶ Y)} {A' : E ⥤ (X' ⟶ Y')}
    (h : ∀ x, A.obj x ≍ A'.obj x) (h' : ∀ {x y : E} (t : x ⟶ y), A.map t ≍ A'.map t) :
    A ≍ A' := by
  subst hX hY
  exact heq_of_eq (CategoryTheory.Functor.hext (fun x => eq_of_heq (h x)) fun _ _ t => h' t)

end

namespace GridPlace

open GridPoint

variable {m a b m' a' b' : ℕ} {L M : GridData k m (Fin (a + 1)) (Fin (b + 1))}
  (φ : ColourMap m' m) (f : Fin (a' + 1) →o Fin (a + 1)) (g : Fin (b' + 1) →o Fin (b + 1))
  {p q : GridPlace.{v} m' a' b'}

/-- The charts of points of a restriction of a grid are those of the grid. -/
theorem chart_pullback (L : GridData k m (Fin (a + 1)) (Fin (b + 1))) (p : GridPlace.{v} m' a' b') :
    chart (L.pullback φ f g) p = chart L ((base φ f g).obj p) :=
  congrArg (fun L => gridChart L p.boxes) (L.pullback_pullback φ f g p.colourMap p.row p.col)

/-- Moves of points of a restriction are moves of points. -/
theorem move_pullback_heq (F : GridHom L M) (u : p ⟶ q) :
    move (F.pullback φ f g) u ≍ move F ((base φ f g).map u) := by
  induction u using Hom.ind with
  | _ φ' f' g' e α hα => exact moveTo_pullback_heq p.colourMap p.row p.col φ' f' g' φ f g F

/-- The transformations of restrictions of icons are those of icons. -/
theorem moveMap_pullback_heq {F G : GridHom L M} (η : F ⟶ G) (u : p ⟶ q) :
    moveMap ((GridHom.pullbackFunctor φ f g).map η) u ≍ moveMap η ((base φ f g).map u) := by
  induction u using Hom.ind with
  | _ φ' f' g' e α hα => exact moveToMap_pullback_heq p.colourMap p.row p.col φ' f' g' φ f g η

variable (L M) in
/-- The index maps of 1-cells between charts are the maps of the boxes. -/
theorem arrow_index_heq (F : GridHom L M) {p q : GridPlace.{v} m a b} (u : p ⟶ q) :
    (arrow F u).index ≍ u.boxMap :=
  HEq.rfl

/-- The 1-cells of restrictions of morphisms of grids are those of the morphisms. -/
theorem arrow_pullback_heq (F : GridHom L M) (u : p ⟶ q) :
    arrow (F.pullback φ f g) u ≍ arrow F ((base φ f g).map u) :=
  chartHom_heq (chart_pullback φ f g L p) (chart_pullback φ f g M q)
    ((arrow_index_heq _ _ (F.pullback φ f g) u).trans
      (arrow_index_heq L M F ((base φ f g).map u)).symm) (move_pullback_heq φ f g F u)

/-- The 2-cells of restrictions of icons are those of the icons. -/
theorem arrowMap_pullback_heq {F G : GridHom L M} (η : F ⟶ G) (u : p ⟶ q) :
    arrowMap ((GridHom.pullbackFunctor φ f g).map η) (rfl : u = u) ≍
      arrowMap η (rfl : (base φ f g).map u = (base φ f g).map u) :=
  chartCell_heq (chart_pullback φ f g L p) (chart_pullback φ f g M q)
    (arrow_pullback_heq φ f g F u) (arrow_pullback_heq φ f g G u) (moveMap_pullback_heq φ f g η u)

variable (k) in
/-- The points of restrictions of grids at places are the points of the grids. -/
theorem isBaseChange_chartFunctor : IsBaseChange
    (chartFunctor k m a b).toStrictlyUnitaryPseudofunctor
    (chartFunctor k m' a' b').toStrictlyUnitaryPseudofunctor
    (GridData.restriction φ f g).toStrictlyUnitaryPseudofunctor (base.{v} φ f g) :=
  isBaseChange_of_strict (chart_pullback φ f g) fun L M p q u =>
    chartFunctor_heq (chart_pullback φ f g L p) (chart_pullback φ f g M q)
      (fun F => arrow_pullback_heq φ f g F u) fun η => arrowMap_pullback_heq φ f g η u

end GridPlace

end BraidedDualizability.BrTensModel
