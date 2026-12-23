import Canon.PrTensor.Presentation.Proofs.GridPoints.GridPlaces
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridPush

/-!
# Points of grids at places

The restriction of a grid to a place has its points, and a morphism of grids and a morphism of
places give a functor between the categories of points: take the image and restrict it.  These
functors are composed strictly.

## Main definitions and results

* `BraidedDualizability.BrTensModel.GridPlace.move`: the functor.
* `BraidedDualizability.BrTensModel.GridPlace.move_comp`, `move_id`: composites and identities.
* `BraidedDualizability.BrTensModel.GridPlace.moveMap`: the transformation that an icon gives.
-/

universe v u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel

variable {k : Type u} [Field k]

namespace GridPoint

section

variable {n : ℕ} {P Q : Type} [Preorder P] [Preorder Q] {L : GridData k n P Q}

/-- Morphisms between equal points with the same components are equal. -/
theorem hom_heq {x x' y y' : GridPoint L} (hx : x = x') (hy : y = y') {u : x ⟶ y} {u' : x' ⟶ y'}
    (h : ∀ (S : Fin n → Bool) {i j : P} (e : i ≤ j) {p q : Q} (g : p ≤ q),
      Hom.box u S e g ≍ Hom.box u' S e g) : u ≍ u' := by
  subst hx hy
  exact heq_of_eq (hom_ext fun S => PlanePoint.hom_ext fun _ _ g _ _ e => eq_of_heq (h S e g))

/-- Transformations between equal functors with the same components are equal. -/
theorem natTrans_heq {C : Type*} [Category* C] {A A' B B' : C ⥤ GridPoint L} (hA : A = A')
    (hB : B = B') {α : A ⟶ B} {α' : A' ⟶ B'}
    (h : ∀ (x : C) (S : Fin n → Bool) {i j : P} (e : i ≤ j) {p q : Q} (g : p ≤ q),
      Hom.box (α.app x) S e g ≍ Hom.box (α'.app x) S e g) : α ≍ α' := by
  subst hA hB
  exact heq_of_eq (NatTrans.ext (funext fun x => hom_ext fun S =>
    PlanePoint.hom_ext fun _ _ g _ _ e => eq_of_heq (h x S e g)))

end

variable {m n n' n'' : ℕ} {P Q P₀ Q₀ P' Q' P'' Q'' : Type} [Preorder P] [Preorder Q]
  [Preorder P₀] [Preorder Q₀] [Preorder P'] [Preorder Q'] [Preorder P''] [Preorder Q'']
  {L M O : GridData k m P Q} {φ₀ : ColourMap n m} {f₀ : P₀ →o P} {e₀ : Q₀ →o Q}
  {φ : ColourMap n' n} {f : P' →o P₀} {e : Q' →o Q₀} {φ' : ColourMap n'' n'} {f' : P'' →o P'}
  {e' : Q'' →o Q'}

variable (L φ₀ f₀ e₀ φ f e) in
/-- The points of a restriction of a restriction of a grid are those of a restriction. -/
def recast : GridPoint ((L.pullback φ₀ f₀ e₀).pullback φ f e) ⥤
    GridPoint (L.pullback (φ.comp φ₀) (f₀.comp f) (e₀.comp e)) :=
  𝟭 (GridPoint (L.pullback (φ.comp φ₀) (f₀.comp f) (e₀.comp e)))

variable (φ₀ f₀ e₀ φ f e) in
/-- The restriction of the image of a point under a morphism of grids. -/
abbrev moveTo (F : GridHom L M) : GridPoint (L.pullback φ₀ f₀ e₀) ⥤
    GridPoint (M.pullback (φ.comp φ₀) (f₀.comp f) (e₀.comp e)) :=
  push (F.pullback φ₀ f₀ e₀) ⋙ restrict (M.pullback φ₀ f₀ e₀) φ f e ⋙ recast M φ₀ f₀ e₀ φ f e

/-- Two images and restrictions of a point are a restriction of the image under the composite. -/
theorem moveTo_obj_moveTo_obj (F : GridHom L M) (G : GridHom M O)
    (x : GridPoint (L.pullback φ₀ f₀ e₀)) :
    (moveTo (φ.comp φ₀) (f₀.comp f) (e₀.comp e) φ' f' e' G).obj
        ((moveTo φ₀ f₀ e₀ φ f e F).obj x) =
      (moveTo φ₀ f₀ e₀ (φ'.comp φ) (f.comp f') (e.comp e') (F.comp G)).obj x := by
  have key {S : Fin m → Bool} {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q)
      {X : (O.plane S).Cell i j h p q g} {Y : (M.plane S).Cell i j h p q g}
      {Z Z' : (L.plane S).Cell i j h p q g} (a : X ≅ (G.box S g h).obj Y)
      (b : Y ≅ (F.box S g h).obj Z) (c : Z ≅ Z') :
      a ≪≫ (G.box S g h).mapIso (b ≪≫ (F.box S g h).mapIso c) =
        (a ≪≫ (G.box S g h).mapIso b) ≪≫ (F.box S g h ⋙ G.box S g h).mapIso c :=
    Iso.ext ((congrArg (a.hom ≫ ·) ((G.box S g h).map_comp _ _)).trans (Category.assoc _ _ _).symm)
  refine ext_of_comparisons (funext fun S => PlanePoint.ext_of_comparisons
    (funext fun p => funext fun q => funext fun g => CollagePoint.ext_of_comparisons rfl
      (fun _ _ => heq_of_eq (key _ _ _ _ _)) fun _ => heq_of_eq (key _ _ _ _ _))
      (fun _ _ _ _ _ => heq_of_eq (key _ _ _ _ _)) fun _ _ _ _ => heq_of_eq (key _ _ _ _ _))
    (fun _ _ _ _ _ _ _ => heq_of_eq (key _ _ _ _ _)) fun _ _ _ _ _ _ _ =>
      heq_of_eq (key _ _ _ _ _)

/-- Two images and restrictions are a restriction of the image under the composite. -/
theorem moveTo_comp (F : GridHom L M) (G : GridHom M O) :
    moveTo φ₀ f₀ e₀ φ f e F ⋙ moveTo (φ.comp φ₀) (f₀.comp f) (e₀.comp e) φ' f' e' G =
      moveTo φ₀ f₀ e₀ (φ'.comp φ) (f.comp f') (e.comp e') (F.comp G) :=
  CategoryTheory.Functor.hext (moveTo_obj_moveTo_obj F G) fun x y _ =>
    hom_heq (moveTo_obj_moveTo_obj F G x) (moveTo_obj_moveTo_obj F G y) fun _ _ _ _ _ _ _ => HEq.rfl

/-- A point, moved along identities. -/
theorem moveTo_id_obj (x : GridPoint (L.pullback φ₀ f₀ e₀)) :
    (moveTo φ₀ f₀ e₀ (ColourMap.id n) OrderHom.id OrderHom.id (GridHom.id L)).obj x = x := by
  refine ext_of_comparisons (funext fun S => PlanePoint.ext_of_comparisons
    (funext fun p => funext fun q => funext fun g => CollagePoint.ext_of_comparisons rfl
      (fun _ _ => heq_of_eq (Iso.ext (Category.id_comp _)))
      fun _ => heq_of_eq (Iso.ext (Category.id_comp _)))
      (fun _ _ _ _ _ => heq_of_eq (Iso.ext (Category.id_comp _)))
      fun _ _ _ _ => heq_of_eq (Iso.ext (Category.id_comp _)))
    (fun _ _ _ _ _ _ _ => heq_of_eq (Iso.ext (Category.id_comp _))) fun _ _ _ _ _ _ _ =>
      heq_of_eq (Iso.ext (Category.id_comp _))

variable (L φ₀ f₀ e₀) in
/-- Moves along identities change nothing. -/
theorem moveTo_id :
    moveTo φ₀ f₀ e₀ (ColourMap.id n) OrderHom.id OrderHom.id (GridHom.id L) = 𝟭 _ :=
  CategoryTheory.Functor.hext moveTo_id_obj fun x y _ =>
    hom_heq (moveTo_id_obj x) (moveTo_id_obj y) fun _ _ _ _ _ _ _ => HEq.rfl

variable (φ₀ f₀ e₀ φ f e) in
/-- The transformation between moves that an icon gives. -/
abbrev moveToMap {F G : GridHom L M} (η : F ⟶ G) :
    moveTo φ₀ f₀ e₀ φ f e F ⟶ moveTo φ₀ f₀ e₀ φ f e G :=
  Functor.whiskerRight (pushIcon ((GridHom.pullbackFunctor φ₀ f₀ e₀).map η))
    (restrict (M.pullback φ₀ f₀ e₀) φ f e ⋙ recast M φ₀ f₀ e₀ φ f e)

/-- The transformation of an icon after a morphism. -/
theorem moveToMap_whiskerLeft (F : GridHom L M) {G G' : GridHom M O} (η : G ⟶ G') :
    moveToMap φ₀ f₀ e₀ (φ'.comp φ) (f.comp f') (e.comp e') (GridHom.hcomp (𝟙 F) η) ≍
      Functor.whiskerLeft (moveTo φ₀ f₀ e₀ φ f e F)
        (moveToMap (φ.comp φ₀) (f₀.comp f) (e₀.comp e) φ' f' e' η) :=
  natTrans_heq (moveTo_comp F G).symm (moveTo_comp F G').symm fun _ _ _ _ _ _ _ _ =>
    heq_of_eq ((congrArg (_ ≫ ·) ((G'.box _ _ _).map_id _)).trans (Category.comp_id _))

/-- The transformation of an icon before a morphism. -/
theorem moveToMap_whiskerRight {F F' : GridHom L M} (η : F ⟶ F') (G : GridHom M O) :
    moveToMap φ₀ f₀ e₀ (φ'.comp φ) (f.comp f') (e.comp e') (GridHom.hcomp η (𝟙 G)) ≍
      Functor.whiskerRight (moveToMap φ₀ f₀ e₀ φ f e η)
        (moveTo (φ.comp φ₀) (f₀.comp f) (e₀.comp e) φ' f' e' G) :=
  natTrans_heq (moveTo_comp F G).symm (moveTo_comp F' G).symm fun _ _ _ _ _ _ _ _ =>
    heq_of_eq (Category.id_comp _)

variable (φ₀ f₀ e₀ φ f e) in
/-- The transformation of an identity. -/
theorem moveToMap_id (F : GridHom L M) : moveToMap φ₀ f₀ e₀ φ f e (𝟙 F) = 𝟙 _ :=
  eq_of_heq (natTrans_heq rfl rfl fun _ _ _ _ _ _ _ _ => HEq.rfl)

variable (φ₀ f₀ e₀ φ f e) in
/-- The transformation of a composite of icons. -/
theorem moveToMap_comp {F G H : GridHom L M} (η : F ⟶ G) (θ : G ⟶ H) :
    moveToMap φ₀ f₀ e₀ φ f e (η ≫ θ) = moveToMap φ₀ f₀ e₀ φ f e η ≫ moveToMap φ₀ f₀ e₀ φ f e θ :=
  eq_of_heq (natTrans_heq rfl rfl fun _ _ _ _ _ _ _ _ => HEq.rfl)

/-- The restriction of the image of a point under a morphism of grids, with given restrictions. -/
def move (F : GridHom L M) : ∀ {φ₁ : ColourMap n' m} {f₁ : P' →o P} {e₁ : Q' →o Q},
    φ.comp φ₀ = φ₁ → f₀.comp f = f₁ → e₀.comp e = e₁ →
      (GridPoint (L.pullback φ₀ f₀ e₀) ⥤ GridPoint (M.pullback φ₁ f₁ e₁))
  | _, _, _, rfl, rfl, rfl => moveTo φ₀ f₀ e₀ φ f e F

/-- The transformation that an icon gives. -/
def moveMap {F G : GridHom L M} (η : F ⟶ G) : ∀ {φ₁ : ColourMap n' m} {f₁ : P' →o P}
    {e₁ : Q' →o Q} (h : φ.comp φ₀ = φ₁) (h' : f₀.comp f = f₁) (h'' : e₀.comp e = e₁),
      move F h h' h'' ⟶ move G h h' h''
  | _, _, _, rfl, rfl, rfl => moveToMap φ₀ f₀ e₀ φ f e η

end GridPoint

namespace GridPlace

open GridPoint

variable {m a b : ℕ} {L M O N : GridData k m (Fin (a + 1)) (Fin (b + 1))}
  {p q s t : GridPlace.{v} m a b}

/-- The restriction of the image of a point under a morphism of grids. -/
def move (F : GridHom L M) (u : p ⟶ q) : GridPoint (L.pullback p.colourMap p.row p.col) ⥤
    GridPoint (M.pullback q.colourMap q.row q.col) :=
  GridPoint.move F u.comp_colourMap u.comp_row u.comp_col

/-- The transformation that an icon gives. -/
def moveMap {F G : GridHom L M} (η : F ⟶ G) (u : p ⟶ q) : move F u ⟶ move G u :=
  GridPoint.moveMap η u.comp_colourMap u.comp_row u.comp_col

variable (L) in
/-- Moves along identities change nothing. -/
theorem move_id (p : GridPlace.{v} m a b) : move (GridHom.id L) (𝟙 p) = 𝟭 _ :=
  moveTo_id L p.colourMap p.row p.col

/-- Moves are composed strictly. -/
theorem move_comp (F : GridHom L M) (G : GridHom M O) (u : p ⟶ q) (v : q ⟶ s) :
    move F u ⋙ move G v = move (F.comp G) (u ≫ v) := by
  induction u using Hom.ind with
  | _ φ f g e α hα =>
  induction v using Hom.ind with
  | _ φ' f' g' e' α' hα' =>
  exact moveTo_comp (φ₀ := p.colourMap) (f₀ := p.row) (e₀ := p.col) (φ := φ) (f := f) (e := g)
    (φ' := φ') (f' := f') (e' := g') F G

/-- The transformation of an identity. -/
theorem moveMap_id (F : GridHom L M) (u : p ⟶ q) : moveMap (𝟙 F) u = 𝟙 _ := by
  induction u using Hom.ind with
  | _ φ f g e α hα => exact moveToMap_id p.colourMap p.row p.col φ f g F

/-- The transformation of a composite of icons. -/
theorem moveMap_comp {F G H : GridHom L M} (η : F ⟶ G) (θ : G ⟶ H) (u : p ⟶ q) :
    moveMap (η ≫ θ) u = moveMap η u ≫ moveMap θ u := by
  induction u using Hom.ind with
  | _ φ f g e α hα => exact moveToMap_comp p.colourMap p.row p.col φ f g η θ

/-- The transformation of an icon after a morphism. -/
theorem moveMap_whiskerLeft (F : GridHom L M) {G G' : GridHom M O} (η : G ⟶ G') (u : p ⟶ q)
    (v : q ⟶ s) : moveMap (GridHom.hcomp (𝟙 F) η) (u ≫ v) ≍
      Functor.whiskerLeft (move F u) (moveMap η v) := by
  induction u using Hom.ind with
  | _ φ f g e α hα =>
  induction v using Hom.ind with
  | _ φ' f' g' e' α' hα' =>
  exact moveToMap_whiskerLeft (φ₀ := p.colourMap) (f₀ := p.row) (e₀ := p.col) (φ := φ) (f := f)
    (e := g) (φ' := φ') (f' := f') (e' := g') F η

/-- The transformation of an icon before a morphism. -/
theorem moveMap_whiskerRight {F F' : GridHom L M} (η : F ⟶ F') (G : GridHom M O) (u : p ⟶ q)
    (v : q ⟶ s) : moveMap (GridHom.hcomp η (𝟙 G)) (u ≫ v) ≍
      Functor.whiskerRight (moveMap η u) (move G v) := by
  induction u using Hom.ind with
  | _ φ f g e α hα =>
  induction v using Hom.ind with
  | _ φ' f' g' e' α' hα' =>
  exact moveToMap_whiskerRight (φ₀ := p.colourMap) (f₀ := p.row) (e₀ := p.col) (φ := φ) (f := f)
    (e := g) (φ' := φ') (f' := f') (e' := g') η G

end GridPlace

end BraidedDualizability.BrTensModel
