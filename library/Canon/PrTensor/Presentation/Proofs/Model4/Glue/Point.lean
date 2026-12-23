import Canon.PrTensor.Presentation.Proofs.Model.Spine.Glue
import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Gluing of multiplicative families of cells

On a chain with two top points a multiplicative family of cells is determined by its restrictions
to the old points and to the two last ones: on a crossing pair of points it is the composite of
the two cells meeting at the junction. Two such families which agree at the junction are
restrictions of one family. In a plane these are the units of the second direction on the boxes
that cross a glued point.

## Main results

* `BraidedDualizability.BrTensModel.exists_glue_point`: two families on the halves, equal at the
  junction, come from a family on all points.
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open Canon TensModel

universe u

variable {k : Type u} [Field k] {I : Type} [Preorder I]

/-- The point shared by the old points and the two last ones. -/
abbrev junctionPoint (I : Type) [Preorder I] : WithTop (WithTop I) := WithTop.some (⊤ : WithTop I)

/-- The first of the two last points. -/
abbrev firstOfLast : WithTop PUnit.{1} := some PUnit.unit

/-- Old points keep their order. -/
theorem coeLe {x y : WithTop I} (h : x ≤ y) :
    LE.le (α := WithTop (WithTop I)) (WithTop.some x) (WithTop.some y) :=
  WithTop.coe_le_coe.2 h

variable {K : Collage k (WithTop (WithTop I))}

/-- An identification of two families of cells on the halves at the junction, compatible with
composition and units. -/
structure PointJunction (e : CollagePoint (K.restrict (Tail.oldPoints I)))
    (e' : CollagePoint (K.restrict (Tail.lastPoints I))) where
  /-- The identification of the two cells at the junction. -/
  iso : (e.cell ⊤ ⊤ le_rfl : K.Cell (junctionPoint I) (junctionPoint I) le_rfl) ≅
    e'.cell firstOfLast firstOfLast le_rfl
  /-- It commutes with composition. -/
  comp : ((e.compIso (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl).hom ≫ iso.hom :
      K.mul (i := junctionPoint I) (j := junctionPoint I) (l := junctionPoint I) le_rfl le_rfl
        (e.cell ⊤ ⊤ le_rfl) (e.cell ⊤ ⊤ le_rfl) ⟶ e'.cell firstOfLast firstOfLast le_rfl) =
    K.mulHom (i := junctionPoint I) (j := junctionPoint I) (l := junctionPoint I) le_rfl le_rfl
      iso.hom iso.hom ≫
      (e'.compIso (i := firstOfLast) (j := firstOfLast) (l := firstOfLast) le_rfl le_rfl).hom
  /-- It commutes with units. -/
  unit : ((e.unitIso ⊤).hom ≫ iso.hom :
      K.unit (junctionPoint I) ⟶ e'.cell firstOfLast firstOfLast le_rfl) =
    (e'.unitIso firstOfLast).hom

/-- Composites in the first variable split. -/
theorem mulHom_comp_fst {i j l : WithTop (WithTop I)} (h : i ≤ j) (h' : j ≤ l)
    {X X' X'' : K.Cell i j h} (f : X ⟶ X') (g : X' ⟶ X'') (Y : K.Cell j l h') :
    K.mulHom h h' (f ≫ g) (𝟙 Y) = K.mulHom h h' f (𝟙 Y) ≫ K.mulHom h h' g (𝟙 Y) := by
  rw [K.mulHom_comp, Category.comp_id]

/-- Composites in the second variable split. -/
theorem mulHom_comp_snd {i j l : WithTop (WithTop I)} (h : i ≤ j) (h' : j ≤ l)
    (X : K.Cell i j h) {Y Y' Y'' : K.Cell j l h'} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    K.mulHom h h' (𝟙 X) (f ≫ g) = K.mulHom h h' (𝟙 X) f ≫ K.mulHom h h' (𝟙 X) g := by
  rw [K.mulHom_comp, Category.comp_id]

namespace PointJunction

variable {e : CollagePoint (K.restrict (Tail.oldPoints I))}
  {e' : CollagePoint (K.restrict (Tail.lastPoints I))} (J : PointJunction e e')

/-- The cell of the last edge. -/
def edgeCell (_J : PointJunction e e') : K.Cell (junctionPoint I) ⊤ le_top :=
  e'.cell firstOfLast ⊤ le_top

/-- The cell at the last point. -/
def endCell (_J : PointJunction e e') : K.Cell ⊤ ⊤ le_rfl := e'.cell ⊤ ⊤ le_rfl

/-- The cell of an old pair of points. -/
def oldCell (_J : PointJunction e e') {x y : WithTop I} (h : x ≤ y) :
    K.Cell x y (coeLe h) :=
  e.cell x y h

/-- The composite of two old cells. -/
def oldComp (J : PointJunction e e') {x y z : WithTop I} (h : x ≤ y) (h' : y ≤ z) :
    K.mul (coeLe h) (coeLe h') (J.oldCell h) (J.oldCell h') ≅
      J.oldCell (h.trans h') :=
  e.compIso h h'

/-- The composite of the last edge with the last point. -/
def edgeComp (J : PointJunction e e') :
    K.mul (le_top : junctionPoint I ≤ ⊤) le_rfl J.edgeCell J.endCell ≅ J.edgeCell :=
  e'.compIso (i := firstOfLast) (j := ⊤) (l := ⊤) le_top le_rfl

/-- The cell at the junction of the last edge. -/
def junctionCell (_J : PointJunction e e') : K.Cell (junctionPoint I) (junctionPoint I) le_rfl :=
  e'.cell firstOfLast firstOfLast le_rfl

/-- The identification at the junction. -/
def junctionIso (J : PointJunction e e') :
    J.oldCell (le_refl (⊤ : WithTop I)) ≅ J.junctionCell :=
  J.iso

/-- The composite of the junction with itself. -/
def junctionSelf (J : PointJunction e e') :
    K.mul (le_rfl : junctionPoint I ≤ _) (le_rfl : junctionPoint I ≤ _) J.junctionCell
        J.junctionCell ≅ J.junctionCell :=
  e'.compIso (i := firstOfLast) (j := firstOfLast) (l := firstOfLast) le_rfl le_rfl

/-- The composite of the junction with the last edge. -/
def junctionComp (J : PointJunction e e') :
    K.mul (le_rfl : junctionPoint I ≤ _) le_top J.junctionCell
        J.edgeCell ≅ J.edgeCell :=
  e'.compIso (i := firstOfLast) (j := firstOfLast) (l := ⊤) le_rfl le_top

/-- The composite of the last point with itself. -/
def endComp (J : PointJunction e e') :
    K.mul (le_rfl : (⊤ : WithTop (WithTop I)) ≤ _) le_rfl J.endCell J.endCell ≅ J.endCell :=
  e'.compIso (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl

/-- The old cell over a point is the unit. -/
def oldUnit (J : PointJunction e e') (x : WithTop I) :
    K.unit (x : WithTop (WithTop I)) ≅ J.oldCell (le_refl x) :=
  e.unitIso x

/-- The cell at the last point is the unit. -/
def endUnit (J : PointJunction e e') : K.unit ⊤ ≅ J.endCell := e'.unitIso ⊤

/-- The cell from an old point to the last one. -/
def newCell : ∀ x : WithTop I, K.Cell x ⊤ le_top
  | none => J.edgeCell
  | some x => K.mul (j := junctionPoint I) (coeLe le_top) le_top
      (J.oldCell (x := some x) le_top) J.edgeCell

/-- A crossing cell is the composite through the junction. -/
def through : ∀ x : WithTop I,
    K.mul (j := junctionPoint I) (coeLe le_top) le_top
      (J.oldCell (x := x) le_top) J.edgeCell ≅ J.newCell x
  | none => K.mulIso le_rfl le_top J.junctionIso (Iso.refl _) ≪≫ J.junctionComp
  | some _ => Iso.refl _

/-- The composite of an old cell with a crossing one. -/
def leftComp {x y : WithTop I} (h : x ≤ y) :
    K.mul (coeLe h) le_top (J.oldCell h) (J.newCell y) ≅ J.newCell x :=
  (K.mulIso (coeLe h) le_top (Iso.refl _) (J.through y)).symm ≪≫
    (K.assoc (coeLe h) (coeLe le_top) le_top _ _ _).symm ≪≫
      K.mulIso (coeLe le_top) le_top (J.oldComp h le_top) (Iso.refl _) ≪≫
        J.through x

/-- The composite of a crossing cell with the last point. -/
def rightComp (x : WithTop I) : K.mul le_top le_rfl (J.newCell x) J.endCell ≅ J.newCell x :=
  (K.mulIso le_top le_rfl (J.through x) (Iso.refl _)).symm ≪≫
    K.assoc (j := junctionPoint I) (coeLe le_top) le_top le_rfl _ _ _ ≪≫
      K.mulIso (coeLe le_top) le_top (Iso.refl _) J.edgeComp ≪≫ J.through x

/-- The composite with an old cell, read through the junction. -/
theorem leftComp_spec {x y : WithTop I} (h : x ≤ y) :
    K.mulHom (coeLe h) le_top (𝟙 (J.oldCell h)) (J.through y).hom ≫
        (J.leftComp h).hom =
      (K.assoc (coeLe h) (coeLe le_top) le_top _ _ _).inv ≫
        K.mulHom (coeLe le_top) le_top (J.oldComp h le_top).hom (𝟙 J.edgeCell) ≫
          (J.through x).hom := by
  simp only [leftComp, Iso.trans_hom, Iso.symm_hom]
  exact (Iso.hom_inv_id_assoc
    (K.mulIso (coeLe h) le_top (Iso.refl _) (J.through y)) _)

/-- The composite with the last point, read through the junction. -/
theorem rightComp_spec (x : WithTop I) :
    K.mulHom le_top le_rfl (J.through x).hom (𝟙 J.endCell) ≫ (J.rightComp x).hom =
      (K.assoc (j := junctionPoint I) (coeLe le_top) le_top le_rfl _ _ _).hom ≫
        K.mulHom (coeLe le_top) le_top (𝟙 (J.oldCell le_top)) J.edgeComp.hom ≫
          (J.through x).hom := by
  simp only [rightComp, Iso.trans_hom, Iso.symm_hom]
  exact (Iso.hom_inv_id_assoc
    (K.mulIso le_top le_rfl (J.through x) (Iso.refl _)) _)

/-- Composites with two old cells are associative. -/
theorem leftComp_assoc {x y z : WithTop I} (h : x ≤ y) (h' : y ≤ z) :
    K.mulHom (coeLe (h.trans h')) le_top (J.oldComp h h').hom (𝟙 (J.newCell z)) ≫
        (J.leftComp (h.trans h')).hom =
      (K.assoc (coeLe h) (coeLe h') le_top _ _ _).hom ≫
        K.mulHom (coeLe h) le_top (𝟙 _) (J.leftComp h').hom ≫
          (J.leftComp h).hom := by
  have e₀ : K.mulHom (coeLe (h.trans h')) (coeLe le_top)
        (J.oldComp h h').hom (𝟙 (J.oldCell (x := z) le_top)) ≫
        (J.oldComp (h.trans h') le_top).hom =
      (K.assoc (coeLe h) (coeLe h')
          (coeLe le_top) _ _ _).hom ≫
        K.mulHom (coeLe h) (coeLe le_top) (𝟙 _)
            (J.oldComp h' le_top).hom ≫ (J.oldComp h le_top).hom := by
    rw [Collage.mulHom_id_right, Collage.mulHom_id_left]
    exact e.compIso_assoc h h' le_top
  rw [← cancel_epi (K.mulIso ((coeLe h).trans (coeLe h')) le_top
    (Iso.refl (K.mul (coeLe h) (coeLe h') (J.oldCell h)
      (J.oldCell h'))) (J.through z)).hom]
  simp only [Collage.mulIso_hom, Iso.refl_hom]
  -- the right hand side
  have r₁ := K.assoc_naturality (coeLe h) (coeLe h')
    (le_top : (z : WithTop (WithTop I)) ≤ ⊤) (𝟙 (J.oldCell h)) (𝟙 (J.oldCell h'))
    (J.through z).hom
  rw [K.mulHom_id] at r₁
  have r₂ : K.mulHom (coeLe h) le_top (𝟙 (J.oldCell h))
        (K.mulHom (coeLe h') le_top (𝟙 (J.oldCell h')) (J.through z).hom) ≫
        K.mulHom (coeLe h) le_top (𝟙 (J.oldCell h)) (J.leftComp h').hom =
      K.mulHom (coeLe h) le_top (𝟙 (J.oldCell h))
          (K.assoc (coeLe h') (coeLe le_top) le_top _ _ _).inv ≫
        K.mulHom (coeLe h) le_top (𝟙 (J.oldCell h))
            (K.mulHom (coeLe le_top) le_top (J.oldComp h' le_top).hom
              (𝟙 J.edgeCell)) ≫
          K.mulHom (coeLe h) le_top (𝟙 (J.oldCell h)) (J.through y).hom := by
    rw [K.mulHom_comp, Category.id_comp, J.leftComp_spec, K.mulHom_comp, K.mulHom_comp]
    simp
  have r₃ := J.leftComp_spec h
  have r₄ := K.assoc_naturality (coeLe h)
    (coeLe (le_top : y ≤ ⊤)) (le_top : junctionPoint I ≤ ⊤) (𝟙 (J.oldCell h))
    (J.oldComp h' le_top).hom (𝟙 J.edgeCell)
  -- the left hand side
  have l₁ : K.mulHom ((coeLe h).trans (coeLe h')) le_top
        (𝟙 _) (J.through z).hom ≫
        K.mulHom (coeLe (h.trans h')) le_top (J.oldComp h h').hom
          (𝟙 (J.newCell z)) =
      K.mulHom (coeLe (h.trans h')) le_top (J.oldComp h h').hom (𝟙 _) ≫
        K.mulHom (coeLe (h.trans h')) le_top (𝟙 _) (J.through z).hom := by
    rw [K.mulHom_comp, K.mulHom_comp]
    simp
  have l₂ := K.assoc_naturality (coeLe (h.trans h'))
    (coeLe (le_top : z ≤ ⊤)) (le_top : junctionPoint I ≤ ⊤)
    (J.oldComp h h').hom (𝟙 (J.oldCell le_top)) (𝟙 J.edgeCell)
  rw [K.mulHom_id] at l₂
  have hp := K.pentagon (coeLe h) (coeLe h')
    (coeLe (le_top : z ≤ ⊤)) (le_top : junctionPoint I ≤ ⊤) (J.oldCell h)
    (J.oldCell h') (J.oldCell le_top) J.edgeCell
  rw [reassoc_of% l₁, J.leftComp_spec (h.trans h'), reassoc_of% r₁, reassoc_of% r₂, r₃]
  have l₃ : K.mulHom (coeLe (h.trans h')) le_top (J.oldComp h h').hom (𝟙 _) ≫
        (K.assoc (coeLe (h.trans h')) (coeLe le_top) le_top (J.oldCell (h.trans h'))
          (J.oldCell le_top) J.edgeCell).inv =
      (K.assoc _ _ _ (K.mul (coeLe h) (coeLe h') (J.oldCell h) (J.oldCell h'))
          (J.oldCell le_top) J.edgeCell).inv ≫
        K.mulHom _ le_top (K.mulHom _ (coeLe le_top) (J.oldComp h h').hom (𝟙 _)) (𝟙 _) := by
    rw [Iso.comp_inv_eq, Category.assoc, l₂, Iso.inv_hom_id_assoc]
  have r₅ : K.mulHom (coeLe h) le_top (𝟙 (J.oldCell h))
          (K.mulHom (coeLe le_top) le_top (J.oldComp h' le_top).hom (𝟙 J.edgeCell)) ≫
        (K.assoc (coeLe h) (coeLe le_top) le_top (J.oldCell h) (J.oldCell le_top)
          J.edgeCell).inv =
      (K.assoc _ _ _ (J.oldCell h) (K.mul (coeLe h') (coeLe le_top) (J.oldCell h')
          (J.oldCell le_top)) J.edgeCell).inv ≫
        K.mulHom _ le_top (K.mulHom (coeLe h) _ (𝟙 _) (J.oldComp h' le_top).hom) (𝟙 _) := by
    rw [Iso.comp_inv_eq, Category.assoc, r₄, Iso.inv_hom_id_assoc]
  have hp' : (K.assoc _ _ _ (K.mul (coeLe h) (coeLe h') (J.oldCell h) (J.oldCell h'))
          (J.oldCell le_top) J.edgeCell).inv ≫
        K.mulHom _ le_top (K.assoc (coeLe h) (coeLe h') (coeLe le_top) (J.oldCell h)
          (J.oldCell h') (J.oldCell le_top)).hom (𝟙 J.edgeCell) =
      (K.assoc (coeLe h) (coeLe h') _ (J.oldCell h) (J.oldCell h')
          (K.mul (coeLe le_top) le_top (J.oldCell le_top) J.edgeCell)).hom ≫
        K.mulHom _ _ (𝟙 _)
            (K.assoc (coeLe h') (coeLe le_top) le_top _ _ _).inv ≫
          (K.assoc _ _ _ (J.oldCell h) _ J.edgeCell).inv := by
    rw [Iso.inv_comp_eq, Collage.mulHom_id_right, Collage.mulHom_id_left]
    refine (Eq.trans ?_ (congrArg (· ≫ K.mulLeft _ _ _
      (K.assoc (coeLe h') (coeLe le_top) le_top _ _ _).inv ≫
        (K.assoc _ _ _ (J.oldCell h) _ J.edgeCell).inv) hp)).trans (Category.assoc _ _ _)
    simp [Collage.mulLeft, Collage.mulRight]
  rw [reassoc_of% l₃, reassoc_of% r₅, K.mulHom_comp_assoc, K.mulHom_comp_assoc, e₀,
    Category.comp_id]
  rw [← Category.comp_id (𝟙 J.edgeCell), ← K.mulHom_comp_assoc, Category.comp_id,
    reassoc_of% hp']

/-- Composites with an old cell and with the last point commute. -/
theorem rightComp_leftComp {x y : WithTop I} (h : x ≤ y) :
    K.mulHom le_top le_rfl (J.leftComp h).hom (𝟙 J.endCell) ≫ (J.rightComp x).hom =
      (K.assoc (coeLe h) le_top le_rfl (J.oldCell h) (J.newCell y) J.endCell).hom ≫
        K.mulHom (coeLe h) le_top (𝟙 _) (J.rightComp y).hom ≫ (J.leftComp h).hom := by
  rw [← cancel_epi (K.mulIso ((coeLe h).trans le_top) le_rfl
    (K.mulIso (coeLe h) le_top (Iso.refl (J.oldCell h)) (J.through y)) (Iso.refl J.endCell)).hom]
  simp only [Collage.mulIso_hom, Iso.refl_hom]
  have r₁ := K.assoc_naturality (coeLe h) (le_top : (y : WithTop (WithTop I)) ≤ ⊤) le_rfl
    (𝟙 (J.oldCell h)) (J.through y).hom (𝟙 J.endCell)
  rw [reassoc_of% r₁, K.mulHom_comp_assoc (Y := J.endCell), Category.id_comp, J.leftComp_spec,
    K.mulHom_comp_assoc (X := J.oldCell h) (X' := J.oldCell h), Category.id_comp,
    J.rightComp_spec]
  simp only [mulHom_comp_fst, mulHom_comp_snd, Category.assoc]
  rw [J.rightComp_spec, J.leftComp_spec]
  have n₁ := K.assoc_naturality (coeLe (le_top : x ≤ ⊤)) (le_top : junctionPoint I ≤ ⊤) le_rfl
    (J.oldComp h le_top).hom (𝟙 J.edgeCell) (𝟙 J.endCell)
  rw [K.mulHom_id] at n₁
  rw [reassoc_of% n₁, K.mulHom_comp_assoc, Category.comp_id, Category.id_comp]
  have n₂ : K.mulHom (coeLe h) le_top (𝟙 (J.oldCell h))
          (K.mulHom (coeLe le_top) le_top (𝟙 (J.oldCell le_top)) J.edgeComp.hom) ≫
        (K.assoc (coeLe h) (coeLe le_top) le_top (J.oldCell h) (J.oldCell le_top)
          J.edgeCell).inv =
      (K.assoc _ _ _ (J.oldCell h) (J.oldCell le_top)
          (K.mul (le_top : junctionPoint I ≤ ⊤) le_rfl J.edgeCell J.endCell)).inv ≫
        K.mulHom _ le_top (𝟙 (K.mul (coeLe h) (coeLe le_top) (J.oldCell h) (J.oldCell le_top)))
          J.edgeComp.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, ← K.mulHom_id (X := J.oldCell h), K.assoc_naturality,
      Iso.inv_hom_id_assoc]
  have hp := K.pentagon (coeLe h) (coeLe (le_top : y ≤ ⊤)) (le_top : junctionPoint I ≤ ⊤) le_rfl
    (J.oldCell h) (J.oldCell le_top) J.edgeCell J.endCell
  have hp' : K.mulHom _ le_rfl
          (K.assoc (coeLe h) (coeLe (le_top : y ≤ ⊤)) (le_top : junctionPoint I ≤ ⊤)
            (J.oldCell h) (J.oldCell le_top) J.edgeCell).inv (𝟙 J.endCell) ≫
        (K.assoc _ _ le_rfl (K.mul (coeLe h) (coeLe le_top) (J.oldCell h) (J.oldCell le_top))
          J.edgeCell J.endCell).hom =
      (K.assoc (coeLe h) _ le_rfl (J.oldCell h)
          (K.mul (coeLe le_top) le_top (J.oldCell le_top) J.edgeCell) J.endCell).hom ≫
        K.mulHom _ _ (𝟙 _)
            (K.assoc (coeLe le_top) le_top le_rfl (J.oldCell le_top) J.edgeCell J.endCell).hom ≫
          (K.assoc _ _ _ (J.oldCell h) (J.oldCell le_top) _).inv := by
    rw [Collage.mulHom_id_right, Collage.mulHom_id_left, ← Category.assoc (K.assoc _ _ _ _ _ _).hom,
      Iso.eq_comp_inv, Category.assoc]
    refine (congrArg (_ ≫ ·) hp.symm).trans ?_
    simp [Collage.mulLeft, Collage.mulRight, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
  rw [reassoc_of% hp', reassoc_of% n₂, K.mulHom_comp_assoc, Category.id_comp, Category.comp_id]

/-- Composites with the last point are associative. -/
theorem rightComp_assoc (x : WithTop I) :
    K.mulHom le_top le_rfl (J.rightComp x).hom (𝟙 J.endCell) ≫ (J.rightComp x).hom =
      (K.assoc (i := (x : WithTop (WithTop I))) le_top le_rfl le_rfl (J.newCell x) J.endCell
          J.endCell).hom ≫
        K.mulHom le_top le_rfl (𝟙 _) J.endComp.hom ≫ (J.rightComp x).hom := by
  have e₁ : K.mulHom (le_top : junctionPoint I ≤ ⊤) le_rfl J.edgeComp.hom (𝟙 J.endCell) ≫
        J.edgeComp.hom =
      (K.assoc (le_top : junctionPoint I ≤ ⊤) le_rfl le_rfl J.edgeCell J.endCell J.endCell).hom ≫
        K.mulHom le_top le_rfl (𝟙 _) J.endComp.hom ≫ J.edgeComp.hom := by
    rw [Collage.mulHom_id_right, Collage.mulHom_id_left]
    exact e'.compIso_assoc (i := firstOfLast) (j := ⊤) (l := ⊤) (p := ⊤) le_top le_rfl le_rfl
  rw [← cancel_epi (K.mulIso (le_top.trans le_rfl) le_rfl
    (K.mulIso le_top le_rfl (J.through x) (Iso.refl J.endCell)) (Iso.refl J.endCell)).hom]
  simp only [Collage.mulIso_hom, Iso.refl_hom]
  have r₁ := K.assoc_naturality (le_top : (x : WithTop (WithTop I)) ≤ ⊤) le_rfl le_rfl
    (J.through x).hom (𝟙 J.endCell) (𝟙 J.endCell)
  rw [K.mulHom_id] at r₁
  have r₂ : K.mulHom le_top le_rfl (J.through x).hom
        (𝟙 (K.mul le_rfl le_rfl J.endCell J.endCell)) ≫
        K.mulHom le_top le_rfl (𝟙 _) J.endComp.hom =
      K.mulHom le_top le_rfl (𝟙 _) J.endComp.hom ≫
        K.mulHom le_top le_rfl (J.through x).hom (𝟙 J.endCell) := by
    rw [K.mulHom_comp, K.mulHom_comp]
    simp
  rw [reassoc_of% r₁, reassoc_of% r₂, J.rightComp_spec, K.mulHom_comp_assoc, Category.comp_id,
    J.rightComp_spec]
  simp only [mulHom_comp_fst, Category.assoc]
  rw [J.rightComp_spec]
  have n₁ := K.assoc_naturality (coeLe (le_top : x ≤ ⊤)) (le_top : junctionPoint I ≤ ⊤) le_rfl
    (𝟙 (J.oldCell (x := x) le_top)) J.edgeComp.hom (𝟙 J.endCell)
  have n₂ := K.assoc_naturality (coeLe (le_top : x ≤ ⊤)) (le_top : junctionPoint I ≤ ⊤) le_rfl
    (𝟙 (J.oldCell (x := x) le_top)) (𝟙 J.edgeCell) J.endComp.hom
  rw [K.mulHom_id] at n₂
  have hp := K.pentagon (coeLe (le_top : x ≤ ⊤)) (le_top : junctionPoint I ≤ ⊤) le_rfl le_rfl
    (J.oldCell (x := x) le_top) J.edgeCell J.endCell J.endCell
  rw [reassoc_of% n₁, K.mulHom_comp_assoc, Category.id_comp, e₁, reassoc_of% n₂,
    K.mulHom_comp_assoc, Category.id_comp]
  simp only [mulHom_comp_snd, Category.assoc]
  rw [Collage.mulHom_id_right, Collage.mulHom_id_left K _ _ _ (K.assoc _ _ _ _ _ _).hom]
  exact (reassoc_of% hp) _

/-- The old unit composes trivially with a crossing cell. -/
theorem leftComp_unit (x : WithTop I) :
    K.mulHom (le_rfl : (x : WithTop (WithTop I)) ≤ x) le_top
          (J.oldUnit x).hom (𝟙 (J.newCell x)) ≫
        (J.leftComp (le_refl x)).hom = (K.lu le_top (J.newCell x)).hom := by
  rw [← cancel_epi (K.mulIso (le_rfl : (x : WithTop (WithTop I)) ≤ x) le_top
    (Iso.refl (K.unit x)) (J.through x)).hom]
  simp only [Collage.mulIso_hom, Iso.refl_hom]
  have r₁ : K.mulHom (le_rfl : (x : WithTop (WithTop I)) ≤ x) le_top (𝟙 (K.unit x))
        (J.through x).hom ≫
        K.mulHom (coeLe (le_refl x)) le_top
          (J.oldUnit x).hom (𝟙 (J.newCell x)) =
      K.mulHom (coeLe (le_refl x)) le_top
          (J.oldUnit x).hom (𝟙 _) ≫
        K.mulHom (coeLe (le_refl x)) le_top (𝟙 _) (J.through x).hom := by
    rw [K.mulHom_comp, K.mulHom_comp]
    simp
  rw [reassoc_of% r₁, J.leftComp_spec, Collage.mulHom_id_left K _ _ _ (J.through x).hom,
    K.lu_naturality]
  have n := K.assoc_naturality (coeLe (le_refl x)) (coeLe (le_top : x ≤ ⊤))
    (le_top : junctionPoint I ≤ ⊤) (J.oldUnit x).hom
    (𝟙 (J.oldCell le_top)) (𝟙 J.edgeCell)
  rw [K.mulHom_id] at n
  have n' : K.mulHom (coeLe (le_refl x)) le_top (J.oldUnit x).hom (𝟙 _) ≫
        (K.assoc _ (coeLe le_top) le_top (J.oldCell (le_refl x)) (J.oldCell le_top)
          J.edgeCell).inv =
      (K.assoc _ _ _ (K.unit x) (J.oldCell le_top) J.edgeCell).inv ≫
        K.mulHom _ le_top (K.mulHom _ (coeLe le_top) (J.oldUnit x).hom (𝟙 _)) (𝟙 _) := by
    rw [Iso.comp_inv_eq, Category.assoc, n, Iso.inv_hom_id_assoc]
  rw [reassoc_of% n', K.mulHom_comp_assoc, Category.comp_id]
  have u : K.mulHom (coeLe (le_refl x)) (coeLe (le_top : x ≤ ⊤))
        (J.oldUnit x).hom (𝟙 (J.oldCell le_top)) ≫
      (J.oldComp (le_refl x) le_top).hom = (K.lu _ (J.oldCell (le_top : x ≤ ⊤))).hom := by
    rw [Collage.mulHom_id_right]
    exact e.compIso_lu (i := x) (j := ⊤) le_top
  rw [u, Collage.mulHom_id_right, ← K.assoc_lu, Category.assoc, Iso.inv_hom_id_assoc]

/-- The unit of the last point composes trivially with a crossing cell. -/
theorem rightComp_unit (x : WithTop I) :
    K.mulHom le_top le_rfl (𝟙 (J.newCell x)) J.endUnit.hom ≫
        (J.rightComp x).hom = (K.ru le_top (J.newCell x)).hom := by
  rw [← cancel_epi (K.mulIso (le_top : (x : WithTop (WithTop I)) ≤ ⊤) le_rfl (J.through x)
    (Iso.refl (K.unit ⊤))).hom]
  simp only [Collage.mulIso_hom, Iso.refl_hom]
  have r₁ : K.mulHom (le_top : (x : WithTop (WithTop I)) ≤ ⊤) le_rfl (J.through x).hom
        (𝟙 (K.unit ⊤)) ≫
        K.mulHom le_top le_rfl (𝟙 (J.newCell x))
          J.endUnit.hom =
      K.mulHom le_top le_rfl (𝟙 _) J.endUnit.hom ≫
        K.mulHom le_top le_rfl (J.through x).hom (𝟙 J.endCell) := by
    rw [K.mulHom_comp, K.mulHom_comp]
    simp
  rw [reassoc_of% r₁, J.rightComp_spec, Collage.mulHom_id_right K _ _ (J.through x).hom,
    K.ru_naturality]
  have n := K.assoc_naturality (coeLe (le_top : x ≤ ⊤)) (le_top : junctionPoint I ≤ ⊤) le_rfl
    (𝟙 (J.oldCell (x := x) le_top)) (𝟙 J.edgeCell)
    J.endUnit.hom
  rw [K.mulHom_id] at n
  rw [reassoc_of% n, K.mulHom_comp_assoc, Category.id_comp]
  have u : K.mulHom (le_top : junctionPoint I ≤ ⊤) le_rfl (𝟙 J.edgeCell)
        J.endUnit.hom ≫ J.edgeComp.hom =
      (K.ru _ J.edgeCell).hom := by
    rw [Collage.mulHom_id_left]
    exact e'.compIso_ru (i := firstOfLast) (j := ⊤) le_top
  rw [u, Collage.mulHom_id_left, reassoc_of% K.assoc_ru]

/-- At the junction a crossing composite is that of the last edge. -/
theorem leftComp_junction :
    (J.leftComp (le_refl (⊤ : WithTop I))).hom =
      K.mulHom (coeLe (le_refl (⊤ : WithTop I))) le_top J.junctionIso.hom (𝟙 J.edgeCell) ≫
        J.junctionComp.hom := by
  have e₁ : K.mulHom (le_rfl : junctionPoint I ≤ _) le_top
        J.junctionSelf.hom
        (𝟙 J.edgeCell) ≫ J.junctionComp.hom =
      (K.assoc (le_rfl : junctionPoint I ≤ _) (le_rfl : junctionPoint I ≤ _) le_top
          J.junctionCell J.junctionCell
          J.edgeCell).hom ≫
        K.mulHom le_rfl le_top (𝟙 _) J.junctionComp.hom ≫ J.junctionComp.hom := by
    rw [Collage.mulHom_id_right, Collage.mulHom_id_left]
    exact e'.compIso_assoc (i := firstOfLast) (j := firstOfLast) (l := firstOfLast) (p := ⊤)
      le_rfl le_rfl le_top
  refine (cancel_epi (K.mulIso (coeLe (le_refl (⊤ : WithTop I))) le_top
    (Iso.refl (J.oldCell (le_refl (⊤ : WithTop I)))) (J.through ⊤)).hom).1 ?_
  refine (J.leftComp_spec (le_refl (⊤ : WithTop I))).trans ?_
  have ht : (J.through ⊤).hom =
      K.mulHom (coeLe (le_refl (⊤ : WithTop I))) le_top J.junctionIso.hom (𝟙 J.edgeCell) ≫
        J.junctionComp.hom := rfl
  have n := K.assoc_naturality (coeLe (le_refl (⊤ : WithTop I)))
    (coeLe (le_refl (⊤ : WithTop I))) (le_top : junctionPoint I ≤ ⊤) J.junctionIso.hom
    J.junctionIso.hom
    (𝟙 J.edgeCell)
  have c : (J.oldComp (le_refl (⊤ : WithTop I)) le_top).hom ≫ J.junctionIso.hom =
      K.mulHom (coeLe (le_refl (⊤ : WithTop I))) (coeLe (le_refl (⊤ : WithTop I))) J.junctionIso.hom
          J.junctionIso.hom ≫
        J.junctionSelf.hom :=
    J.comp
  rw [Iso.inv_comp_eq, ht]
  change K.mulHom (coeLe (le_refl (⊤ : WithTop I))) le_top
        (J.oldComp (le_refl (⊤ : WithTop I)) le_top).hom (𝟙 J.edgeCell) ≫
      (K.mulHom (coeLe (le_refl (⊤ : WithTop I))) le_top J.junctionIso.hom (𝟙 J.edgeCell) ≫
        J.junctionComp.hom) =
    (K.assoc (coeLe (le_refl (⊤ : WithTop I))) (coeLe (le_refl (⊤ : WithTop I))) le_top
        (J.oldCell (le_refl (⊤ : WithTop I))) (J.oldCell (le_refl (⊤ : WithTop I)))
        J.edgeCell).hom ≫
      K.mulHom (coeLe (le_refl (⊤ : WithTop I))) le_top
          (𝟙 (J.oldCell (le_refl (⊤ : WithTop I))))
          (K.mulHom (coeLe (le_refl (⊤ : WithTop I))) le_top J.junctionIso.hom (𝟙 J.edgeCell) ≫
            J.junctionComp.hom) ≫
        (K.mulHom (coeLe (le_refl (⊤ : WithTop I))) le_top J.junctionIso.hom (𝟙 J.edgeCell) ≫
          J.junctionComp.hom)
  rw [K.mulHom_comp_assoc, Category.comp_id, c]
  refine (congrArg (· ≫ _) (mulHom_comp_fst (K := K) _ _ _ _ _)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₁)).trans ?_
  refine ((reassoc_of% n) _).trans (congrArg (_ ≫ ·) ?_)
  rw [K.mulHom_comp_assoc, K.mulHom_comp_assoc]
  simp

/-- At the junction a composite with the last point is that of the last edge. -/
theorem rightComp_junction : (J.rightComp ⊤).hom = J.edgeComp.hom := by
  have e₁ : K.mulHom (le_top : junctionPoint I ≤ ⊤) le_rfl J.junctionComp.hom (𝟙 J.endCell) ≫
        J.edgeComp.hom =
      (K.assoc (le_rfl : junctionPoint I ≤ _) le_top le_rfl
          J.junctionCell J.edgeCell J.endCell).hom ≫
        K.mulHom le_rfl le_top (𝟙 _) J.edgeComp.hom ≫ J.junctionComp.hom := by
    rw [Collage.mulHom_id_right, Collage.mulHom_id_left]
    exact e'.compIso_assoc (i := firstOfLast) (j := firstOfLast) (l := ⊤) (p := ⊤)
      le_rfl le_top le_rfl
  refine (cancel_epi (K.mulIso (le_top : junctionPoint I ≤ ⊤) le_rfl (J.through ⊤)
    (Iso.refl J.endCell)).hom).1 ?_
  refine (J.rightComp_spec ⊤).trans ?_
  have ht : (J.through ⊤).hom =
      K.mulHom (coeLe (le_refl (⊤ : WithTop I))) le_top J.junctionIso.hom (𝟙 J.edgeCell) ≫
        J.junctionComp.hom := rfl
  have n := K.assoc_naturality (coeLe (le_refl (⊤ : WithTop I)))
    (le_top : junctionPoint I ≤ ⊤) (le_rfl : (⊤ : WithTop (WithTop I)) ≤ ⊤) J.junctionIso.hom
    (𝟙 J.edgeCell) (𝟙 J.endCell)
  rw [K.mulHom_id] at n
  rw [ht]
  change (K.assoc (coeLe (le_refl (⊤ : WithTop I))) (le_top : junctionPoint I ≤ ⊤) le_rfl
        (J.oldCell (le_refl (⊤ : WithTop I))) J.edgeCell J.endCell).hom ≫
      K.mulHom (coeLe (le_refl (⊤ : WithTop I))) le_top
          (𝟙 (J.oldCell (le_refl (⊤ : WithTop I)))) J.edgeComp.hom ≫
        (K.mulHom (coeLe (le_refl (⊤ : WithTop I))) le_top J.junctionIso.hom (𝟙 J.edgeCell) ≫
          J.junctionComp.hom) =
    K.mulHom (le_top : junctionPoint I ≤ ⊤) le_rfl
        (K.mulHom (coeLe (le_refl (⊤ : WithTop I))) le_top J.junctionIso.hom (𝟙 J.edgeCell) ≫
          J.junctionComp.hom) (𝟙 J.endCell) ≫
      J.edgeComp.hom
  refine Eq.symm ((congrArg (· ≫ _) (mulHom_comp_fst (K := K) _ _ _ _ _)).trans ?_)
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₁)).trans ?_
  refine ((reassoc_of% n) _).trans (congrArg (_ ≫ ·) ?_)
  rw [K.mulHom_comp_assoc, K.mulHom_comp_assoc]
  simp

/-- The cells of the glued family. -/
def gluedCell : ∀ (i j : WithTop (WithTop I)) (h : i ≤ j), K.Cell i j h
  | some _, some _, h => J.oldCell (WithTop.coe_le_coe.1 h)
  | some x, none, _ => J.newCell x
  | none, none, _ => J.endCell
  | none, some y, h => absurd h (WithTop.not_top_le_coe y)

/-- The composites of the glued family. -/
def gluedComp : ∀ {i j l : WithTop (WithTop I)} (h : i ≤ j) (h' : j ≤ l),
    K.mul h h' (J.gluedCell i j h) (J.gluedCell j l h') ≅ J.gluedCell i l (h.trans h')
  | some _, some _, some _, h, h' => J.oldComp (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h')
  | some _, some _, none, h, _ => J.leftComp (WithTop.coe_le_coe.1 h)
  | some x, none, none, _, _ => J.rightComp x
  | none, none, none, _, _ => J.endComp
  | _, none, some z, _, h' => absurd h' (WithTop.not_top_le_coe z)
  | none, some y, _, h, _ => absurd h (WithTop.not_top_le_coe y)

/-- The units of the glued family. -/
def gluedUnit : ∀ i : WithTop (WithTop I), K.unit i ≅ J.gluedCell i i le_rfl
  | some x => J.oldUnit x
  | none => J.endUnit

/-- The glued family of cells. -/
def glue : CollagePoint K where
  cell := J.gluedCell
  compIso := J.gluedComp
  unitIso := J.gluedUnit
  compIso_assoc {i j l p} h h' h'' :=
    match i, j, l, p, h, h', h'' with
    | some x, some y, some z, some v, h, h', h'' => e.compIso_assoc (i := x) (j := y) (l := z)
      (p := v) (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h') (WithTop.coe_le_coe.1 h'')
    | some _, some _, some _, none, h, h', _ => by
      have w := J.leftComp_assoc (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h')
      simp only [Collage.mulHom_id_right, Collage.mulHom_id_left] at w
      exact w
    | some _, some _, none, none, h, _, _ => by
      have w := J.rightComp_leftComp (WithTop.coe_le_coe.1 h)
      simp only [Collage.mulHom_id_right, Collage.mulHom_id_left] at w
      exact w
    | some x, none, none, none, _, _, _ => by
      have w := J.rightComp_assoc x
      simp only [Collage.mulHom_id_right, Collage.mulHom_id_left] at w
      exact w
    | none, none, none, none, _, _, _ => e'.compIso_assoc (i := ⊤) (j := ⊤) (l := ⊤) (p := ⊤)
      le_rfl le_rfl le_rfl
    | _, _, none, some v, _, _, h'' => absurd h'' (WithTop.not_top_le_coe v)
    | _, none, some z, _, _, h', _ => absurd h' (WithTop.not_top_le_coe z)
    | none, some y, _, _, h, _, _ => absurd h (WithTop.not_top_le_coe y)
  compIso_lu {i j} h :=
    match i, j, h with
    | some x, some y, h => e.compIso_lu (i := x) (j := y) (WithTop.coe_le_coe.1 h)
    | some x, none, _ => by
      have w := J.leftComp_unit x
      simp only [Collage.mulHom_id_right] at w
      exact w
    | none, none, _ => e'.compIso_lu (i := ⊤) (j := ⊤) le_rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)
  compIso_ru {i j} h :=
    match i, j, h with
    | some x, some y, h => e.compIso_ru (i := x) (j := y) (WithTop.coe_le_coe.1 h)
    | some x, none, _ => by
      have w := J.rightComp_unit x
      simp only [Collage.mulHom_id_left] at w
      exact w
    | none, none, _ => e'.compIso_ru (i := ⊤) (j := ⊤) le_rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)

/-- The glued family restricts exactly to the old one. -/
theorem glue_restrict_old : J.glue.restrict (Tail.oldPoints I) = e := rfl

end PointJunction

/-- Families of cells with the same cells and composites are equal. -/
theorem point_ext_of_heq {P : Type} [Preorder P] {B : Collage k P} {e e' : CollagePoint B}
    (cell : ∀ i j h, e.cell i j h = e'.cell i j h)
    (compIso : ∀ {i j l} (h : i ≤ j) (h' : j ≤ l), HEq (e.compIso h h') (e'.compIso h h'))
    (unitIso : ∀ i, HEq (e.unitIso i) (e'.unitIso i)) : e = e' := by
  obtain ⟨c, m, u, _, _, _⟩ := e
  obtain ⟨c', m', u', _, _, _⟩ := e'
  obtain rfl : c = c' := funext fun i ↦ funext fun j ↦ funext fun h ↦ cell i j h
  obtain rfl : @m = @m' := by
    funext i j l h h'
    exact eq_of_heq (compIso h h')
  obtain rfl : u = u' := funext fun i ↦ eq_of_heq (unitIso i)
  rfl

/-- Equal families at one point are identified by an isomorphism compatible with composition and
units. -/
theorem point_iso_of_eq {P : Type} [Preorder P] {B : Collage k P} {e e' : CollagePoint B}
    (h : e = e') (i : P) : ∃ ζ : e.cell i i le_rfl ≅ e'.cell i i le_rfl,
      (∃ hc : e.cell i i le_rfl = e'.cell i i le_rfl, ζ = eqToIso hc) ∧
      (e.compIso (i := i) (j := i) (l := i) le_rfl le_rfl).hom ≫ ζ.hom =
        B.mulHom le_rfl le_rfl ζ.hom ζ.hom ≫
          (e'.compIso (i := i) (j := i) (l := i) le_rfl le_rfl).hom ∧
      (e.unitIso i).hom ≫ ζ.hom = (e'.unitIso i).hom := by
  subst h
  exact ⟨Iso.refl _, ⟨rfl, rfl⟩,
    (Category.comp_id _).trans ((congrArg (· ≫ _) (B.mulHom_id le_rfl le_rfl _ _)).trans
      (Category.id_comp _)).symm, Category.comp_id _⟩

/-- Two families of cells on the halves which are equal at the junction come from one family. -/
theorem exists_glue_point (e : CollagePoint (K.restrict (Tail.oldPoints I)))
    (e' : CollagePoint (K.restrict (Tail.lastPoints I)))
    (h : (e.restrict (OrderHom.const PUnit.{1} (⊤ : WithTop I)) :
        CollagePoint (K.restrict (OrderHom.const PUnit.{1} (junctionPoint I)))) =
      e'.restrict (OrderHom.const PUnit.{1} firstOfLast)) :
    ∃ E : CollagePoint K,
      E.restrict (Tail.oldPoints I) = e ∧ E.restrict (Tail.lastPoints I) = e' := by
  obtain ⟨ζ, ⟨hc, rfl⟩, hcomp, hunit⟩ := point_iso_of_eq h PUnit.unit
  let J : PointJunction e e' := ⟨eqToIso hc, hcomp, hunit⟩
  refine ⟨J.glue, J.glue_restrict_old, ?_⟩
  have hcell : ∀ i j hij, (J.glue.restrict (Tail.lastPoints I)).cell i j hij = e'.cell i j hij :=
    fun i j hij ↦
    match i, j, hij with
    | some ⟨⟩, some ⟨⟩, _ => hc
    | some ⟨⟩, none, _ => rfl
    | none, none, _ => rfl
    | none, some y, hij => absurd hij (WithTop.not_top_le_coe y)
  have hiso : ∀ {i : WithTop (WithTop I)} {l : WithTop (WithTop I)}
      (h₁ : i ≤ junctionPoint I) (h₂ : junctionPoint I ≤ l) {a b : K.Cell i (junctionPoint I) h₁}
      (u : a = b) (c : K.Cell (junctionPoint I) l h₂) {X : K.Cell i l (h₁.trans h₂)}
      (m : K.mul h₁ h₂ a c ≅ X) (m' : K.mul h₁ h₂ b c ≅ X),
      m.hom = K.mulHom h₁ h₂ (eqToHom u) (𝟙 c) ≫ m'.hom → HEq m m' := by
    intro i l h₁ h₂ a b u c X m m' e₂
    subst u
    exact heq_of_eq (Iso.ext (e₂.trans ((congrArg (· ≫ _) (K.mulHom_id h₁ h₂ a c)).trans
      (Category.id_comp _))))
  have hself : ∀ {a b : K.Cell (junctionPoint I) (junctionPoint I) le_rfl} (u : a = b)
      (m : K.mul le_rfl le_rfl a a ≅ a) (m' : K.mul le_rfl le_rfl b b ≅ b),
      m.hom ≫ eqToHom u = K.mulHom le_rfl le_rfl (eqToHom u) (eqToHom u) ≫ m'.hom →
        HEq m m' := by
    intro a b u m m' e₂
    subst u
    exact heq_of_eq (Iso.ext ((Category.comp_id _).symm.trans (e₂.trans
      ((congrArg (· ≫ _) (K.mulHom_id le_rfl le_rfl a a)).trans (Category.id_comp _)))))
  have hpt : ∀ {a b : K.Cell (junctionPoint I) (junctionPoint I) le_rfl} (u : a = b)
      (m : K.unit (junctionPoint I) ≅ a) (m' : K.unit (junctionPoint I) ≅ b),
      m.hom ≫ eqToHom u = m'.hom → HEq m m' := by
    intro a b u m m' e₂
    subst u
    exact heq_of_eq (Iso.ext ((Category.comp_id _).symm.trans e₂))
  refine point_ext_of_heq hcell (fun {i j l} hij hjl ↦ ?_) fun i ↦ ?_
  · exact match i, j, l, hij, hjl with
    | some ⟨⟩, some ⟨⟩, some ⟨⟩, _, _ => hself hc _ _ hcomp
    | some ⟨⟩, some ⟨⟩, none, _, _ => hiso le_rfl le_top hc J.edgeCell _ _ J.leftComp_junction
    | some ⟨⟩, none, none, _, _ => heq_of_eq (Iso.ext J.rightComp_junction)
    | none, none, none, _, _ => HEq.rfl
    | _, none, some z, _, hjl => absurd hjl (WithTop.not_top_le_coe z)
    | none, some y, _, hij, _ => absurd hij (WithTop.not_top_le_coe y)
  · exact match i with
    | some ⟨⟩ => hpt hc _ _ hunit
    | none => HEq.rfl

end BraidedDualizability.BrTensModel

end
