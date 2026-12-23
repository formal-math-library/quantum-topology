import Canon.PrTensor.Presentation.Proofs.GridPoints.PlanePoints
import Canon.PrTensor.Presentation.Proofs.GridPoints.RowPush
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneIcon

/-!
# Images of points of planes

A morphism of planes sends points to points, functorially, and an icon gives a transformation.

## Main definitions

* `BraidedDualizability.BrTensModel.PlanePoint.push`: the images of points.
* `BraidedDualizability.BrTensModel.PlanePoint.pushIcon`: the transformation of an icon.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel.PlanePoint

open TensModel

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B C : Plane k P Q}

/-- The image of a point under a morphism of planes. -/
@[simps]
def pushObj (F : PlaneHom A B) (x : PlanePoint A) : PlanePoint B where
  row p q g := CollagePoint.pushObj (F.row p q g) (x.row p q g)
  vcompIso g g' _ _ h := F.vμ g g' h _ _ ≪≫ (F.box (g.trans g') h).mapIso (x.vcompIso g g' h)
  vunitIso p _ _ h := F.vε p h ≪≫ (F.box le_rfl h).mapIso (x.vunitIso p h)
  vcompIso_assoc g g' g'' i j h :=
    (CollagePoint.pushObj (F.col i j h) (x.col i j h)).compIso_assoc g g' g''
  vcompIso_lu g i j h := (CollagePoint.pushObj (F.col i j h) (x.col i j h)).compIso_lu g
  vcompIso_ru g i j h := (CollagePoint.pushObj (F.col i j h) (x.col i j h)).compIso_ru g
  vcompIso_comp {p q r} g g' {i j l} h h' := by
    change ((B.vprod g g').interchange h h' _ _ _ _).hom ≫ (B.vprod g g').map (h.trans h')
        (((F.row p q g).μ h h' _ _).hom ≫ (F.box g (h.trans h')).map _)
        (((F.row q r g').μ h h' _ _).hom ≫ (F.box g' (h.trans h')).map _) ≫
          (F.vμ g g' (h.trans h') _ _).hom ≫ (F.box (g.trans g') (h.trans h')).map _ =
      (B.row p r (g.trans g')).mulHom h h' ((F.vμ g g' h _ _).hom ≫ (F.box (g.trans g') h).map _)
          ((F.vμ g g' h' _ _).hom ≫ (F.box (g.trans g') h').map _) ≫
        ((F.row p r (g.trans g')).μ h h' _ _).hom ≫ (F.box (g.trans g') (h.trans h')).map _
    rw [← CollageProduct.map_comp, Category.assoc,
      reassoc_of% (F.vμ_naturality g g' (h.trans h') _ _),
      reassoc_of% (F.vμ_comp g g' h h' _ _ _ _), ← (B.row p r (g.trans g')).mulHom_comp,
      Category.assoc, (F.row p r (g.trans g')).μ_naturality_assoc]
    simp only [← Functor.map_comp]
    rw [← x.vcompIso_comp g g' h h']
  vcompIso_unit {p q r} g g' i := by
    change ((B.vprod g g').unitIso i).hom ≫ (B.vprod g g').map le_rfl
        (((F.row p q g).ε i).hom ≫ (F.box g le_rfl).map _)
        (((F.row q r g').ε i).hom ≫ (F.box g' le_rfl).map _) ≫
          (F.vμ g g' le_rfl _ _).hom ≫ (F.box (g.trans g') le_rfl).map _ =
      ((F.row p r (g.trans g')).ε i).hom ≫ (F.box (g.trans g') le_rfl).map _
    rw [← CollageProduct.map_comp, Category.assoc,
      reassoc_of% (F.vμ_naturality g g' le_rfl _ _), reassoc_of% (F.vμ_unit g g' i)]
    simp only [← Functor.map_comp]
    rw [← x.vcompIso_unit g g' i]
  vunitIso_comp p {i j l} h h' := by
    change _ ≫ (F.vε p (h.trans h')).hom ≫ (F.box le_rfl (h.trans h')).map _ =
      (B.row p p le_rfl).mulHom h h' ((F.vε p h).hom ≫ (F.box le_rfl h).map _)
          ((F.vε p h').hom ≫ (F.box le_rfl h').map _) ≫
        ((F.row p p le_rfl).μ h h' _ _).hom ≫ (F.box le_rfl (h.trans h')).map _
    rw [reassoc_of% (F.vε_comp p h h'), ← (B.row p p le_rfl).mulHom_comp, Category.assoc,
      (F.row p p le_rfl).μ_naturality_assoc]
    simp only [← Functor.map_comp]
    rw [x.vunitIso_comp p h h']
  vunitIso_unit p i := by
    change _ ≫ (F.vε p le_rfl).hom ≫ (F.box le_rfl le_rfl).map _ =
      ((F.row p p le_rfl).ε i).hom ≫ (F.box le_rfl le_rfl).map _
    rw [reassoc_of% (F.vε_unit p i), ← Functor.map_comp, x.vunitIso_unit p i]

/-- The images of points under a morphism of planes. -/
@[simps]
def push (F : PlaneHom A B) : PlanePoint A ⥤ PlanePoint B where
  obj := pushObj F
  map u :=
    { app := fun p q g => (CollagePoint.push (F.row p q g)).map (u.app p q g)
      vcomp_comm := fun {p q r} g g' {i j} h => by
        change ((F.vμ g g' h _ _).hom ≫ (F.box (g.trans g') h).map _) ≫
            (F.box (g.trans g') h).map _ =
          (B.vprod g g').map h ((F.box g h).map _) ((F.box g' h).map _) ≫
            (F.vμ g g' h _ _).hom ≫ (F.box (g.trans g') h).map _
        rw [reassoc_of% (F.vμ_naturality g g' h _ _), Category.assoc, ← Functor.map_comp,
          ← Functor.map_comp, u.vcomp_comm]
      vunit_comm := fun p {i j} h => by
        change ((F.vε p h).hom ≫ (F.box le_rfl h).map _) ≫ (F.box le_rfl h).map _ =
          (F.vε p h).hom ≫ (F.box le_rfl h).map _
        rw [Category.assoc, ← Functor.map_comp, u.vunit_comm] }
  map_id _ := hom_ext fun p q g i j h => ((F.row p q g).app i j h).map_id _
  map_comp _ _ := hom_ext fun p q g i j h => ((F.row p q g).app i j h).map_comp _ _

/-- The transformation of the images of points that an icon gives. -/
@[simps]
def pushIcon {F G : PlaneHom A B} (η : F ⟶ G) : push F ⟶ push G where
  app x :=
    { app := fun p q g => (CollagePoint.pushIcon (η.app p q g)).app (x.row p q g)
      vcomp_comm := fun {p q r} g g' {i j} h => by
        change ((F.vμ g g' h _ _).hom ≫ (F.box (g.trans g') h).map _) ≫
            PlaneHom.Icon.cellApp η (g.trans g') h _ =
          (B.vprod g g').map h (PlaneHom.Icon.cellApp η g h _) (PlaneHom.Icon.cellApp η g' h _) ≫
            (G.vμ g g' h _ _).hom ≫ (G.box (g.trans g') h).map _
        rw [Category.assoc, NatTrans.naturality, reassoc_of% (η.vμ_comm g g' h _ _)]
      vunit_comm := fun p {i j} h => by
        change ((F.vε p h).hom ≫ (F.box le_rfl h).map _) ≫ PlaneHom.Icon.cellApp η le_rfl h _ =
          (G.vε p h).hom ≫ (G.box le_rfl h).map _
        rw [Category.assoc, NatTrans.naturality, reassoc_of% (η.vε_comm p h)] }
  naturality _ _ u := hom_ext fun p q g i j h =>
    ((η.app p q g).app i j h).naturality ((u.app p q g).app i j h)

/-- Points with the same rows and comparisons are equal. -/
theorem ext_of_comparisons {x y : PlanePoint A} (row : x.row = y.row)
    (hc : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j),
      x.vcompIso g g' h ≍ y.vcompIso g g' h)
    (hu : ∀ (p : Q) {i j : P} (h : i ≤ j), x.vunitIso p h ≍ y.vunitIso p h) : x = y := by
  obtain ⟨r, μ, ε⟩ := x
  obtain ⟨r', μ', ε'⟩ := y
  cases row
  obtain rfl : @μ = @μ' := by
    funext p q r g g' i j h
    exact eq_of_heq (hc g g' h)
  obtain rfl : @ε = @ε' := by
    funext p i j h
    exact eq_of_heq (hu p h)
  rfl

/-- The image of a point under a composite is the image of its image. -/
theorem pushObj_comp (F : PlaneHom A B) (G : PlaneHom B C) (x : PlanePoint A) :
    pushObj G (pushObj F x) = pushObj (F.comp G) x :=
  ext_of_comparisons
    (funext fun _ => funext fun _ => funext fun _ => CollagePoint.pushObj_comp _ _ _)
    (fun _ _ _ _ _ => heq_of_eq (Iso.ext ((congrArg (_ ≫ ·) ((G.box _ _).map_comp _ _)).trans
      (Category.assoc _ _ _).symm)))
    fun _ _ _ _ => heq_of_eq (Iso.ext ((congrArg (_ ≫ ·) ((G.box _ _).map_comp _ _)).trans
      (Category.assoc _ _ _).symm))

/-- The image of a point under the identity is the point. -/
theorem pushObj_id (x : PlanePoint A) : pushObj (PlaneHom.id A) x = x :=
  ext_of_comparisons (funext fun _ => funext fun _ => funext fun _ => CollagePoint.pushObj_id _)
    (fun _ _ _ _ _ => heq_of_eq (Iso.ext (Category.id_comp _)))
    fun _ _ _ _ => heq_of_eq (Iso.ext (Category.id_comp _))

end BraidedDualizability.BrTensModel.PlanePoint
