import Canon.PrTensor.Presentation.Proofs.Model.CollageInverse
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneIcon

/-!
# Inverting morphisms of planes

If every functor of a morphism of planes is an equivalence, the inverse morphisms of the rows and
of the columns form a morphism of planes in the opposite direction, inverse up to icons.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneHom.inverse`: the inverse of a morphism all of whose
  functors are equivalences.
* `BraidedDualizability.BrTensModel.PlaneHom.rowFunctor`: the morphism of a row, on icons.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B : Plane k P Q}

namespace PlaneHom

/-- The morphism of a row, as a functor on icons. -/
def rowFunctor (p q : Q) (g : p ≤ q) :
    PlaneHom A B ⥤ CollageHom (A.row p q g) (B.row p q g) where
  obj F := F.row p q g
  map η := η.app p q g

variable (F : PlaneHom A B) [∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence]

instance (i j : P) (h : i ≤ j) (p q : Q) (g : p ≤ q) :
    ((F.col i j h).app p q g).IsEquivalence :=
  inferInstanceAs ((F.row p q g).app i j h).IsEquivalence

/-- The inverse comparison of compositions along `Q`: that of the inverse of a column. -/
def invvμ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    (X : B.Cell i j h p q g) (Y : B.Cell i j h q r g') :
    A.vmul g g' h (((F.row p q g).invApp i j h).obj X) (((F.row q r g').invApp i j h).obj Y) ≅
      ((F.row p r (g.trans g')).invApp i j h).obj (B.vmul g g' h X Y) :=
  (F.col i j h).invμ g g' X Y

/-- The inverse comparison of units along `Q`: that of the inverse of a column. -/
def invvε (p : Q) {i j : P} (h : i ≤ j) :
    (A.vpoint p).cell i j h ≅
      ((F.row p p le_rfl).invApp i j h).obj ((B.vpoint p).cell i j h) :=
  (F.col i j h).invε p

/-- The inverse comparison of compositions along `Q`, seen through the morphism. -/
theorem map_invvμ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    (X : B.Cell i j h p q g) (Y : B.Cell i j h q r g') :
    (F.box (g.trans g') h).map (F.invvμ g g' h X Y).hom ≫
        ((F.row p r (g.trans g')).counitAt h (B.vmul g g' h X Y)).hom =
      (F.vμ g g' h _ _).inv ≫
        (B.vprod g g').map h ((F.row p q g).counitAt h X).hom
          ((F.row q r g').counitAt h Y).hom :=
  (F.col i j h).map_invμ g g' X Y

/-- The inverse comparison of units along `Q`, seen through the morphism. -/
theorem map_invvε (p : Q) {i j : P} (h : i ≤ j) :
    (F.box le_rfl h).map (F.invvε p h).hom ≫
        ((F.row p p le_rfl).counitAt h ((B.vpoint p).cell i j h)).hom = (F.vε p h).inv :=
  (F.col i j h).map_invε p

omit [∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence] in
/-- The inverse comparisons of compositions along `Q` are natural. -/
theorem vμ_inv_naturality {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    {X X' : A.Cell i j h p q g} (f : X ⟶ X') {Y Y' : A.Cell i j h q r g'} (f' : Y ⟶ Y') :
    (F.box (g.trans g') h).map ((A.vprod g g').map h f f') ≫ (F.vμ g g' h X' Y').inv =
      (F.vμ g g' h X Y).inv ≫ (B.vprod g g').map h ((F.box g h).map f) ((F.box g' h).map f') := by
  rw [Iso.comp_inv_eq, Category.assoc, F.vμ_naturality g g' h f f', Iso.inv_hom_id_assoc]

/-- The image of the inverse comparison along `P`, with both counits together. -/
theorem map_invμ_mulHom {p q : Q} (g : p ≤ q) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : B.Cell i j h p q g) (Y : B.Cell j l h' p q g) :
    (F.box g (h.trans h')).map ((F.row p q g).invμ h h' X Y).hom ≫
        ((F.row p q g).counitAt (h.trans h') ((B.row p q g).mul h h' X Y)).hom =
      ((F.row p q g).μ h h' _ _).inv ≫
        (B.row p q g).mulHom h h' ((F.row p q g).counitAt h X).hom
          ((F.row p q g).counitAt h' Y).hom :=
  (F.row p q g).map_invμ h h' X Y

/-- The inverse morphism. -/
def inverse : PlaneHom B A where
  row p q g := (F.row p q g).inverse
  vμ g g' _ _ h X Y := F.invvμ g g' h X Y
  vε p _ _ h := F.invvε p h
  vequiv p i j h := inferInstanceAs ((F.row p p le_rfl).app i j h).inv.IsEquivalence
  vμ_naturality_left g g' i j h := (F.col i j h).inverse.μ_naturality_left g g'
  vμ_naturality_right g g' i j h := (F.col i j h).inverse.μ_naturality_right g g'
  vμ_assoc g g' g'' i j h := (F.col i j h).inverse.μ_assoc g g' g''
  vμ_lu g i j h := (F.col i j h).inverse.μ_lu g
  vμ_ru g i j h := (F.col i j h).inverse.μ_ru g
  vμ_comp {p q r} g g' {i j l} h h' X Y X' Y' := by
    change ((A.vprod g g').interchange h h' _ _ _ _).hom ≫
        (A.vprod g g').map (h.trans h') ((F.row p q g).invμ h h' X X').hom
          ((F.row q r g').invμ h h' Y Y').hom ≫ (F.invvμ g g' (h.trans h') _ _).hom =
      (A.row p r (g.trans g')).mulHom h h' (F.invvμ g g' h X Y).hom
          (F.invvμ g g' h' X' Y').hom ≫
        ((F.row p r (g.trans g')).invμ h h' _ _).hom ≫
          ((F.row p r (g.trans g')).invApp i l (h.trans h')).map _
    apply (F.box (g.trans g') (h.trans h')).map_injective
    rw [← cancel_mono ((F.row p r (g.trans g')).counitAt (h.trans h') _).hom]
    simp only [Functor.map_comp, Category.assoc]
    rw [F.map_invvμ, reassoc_of% (F.vμ_inv_naturality g g' (h.trans h') _ _),
      CollageProduct.map_comp, F.map_invμ_mulHom, F.map_invμ_mulHom,
      (F.row p r (g.trans g')).counit_naturality,
      reassoc_of% (F.map_invμ_mulHom (g.trans g') h h' (B.vmul g g' h X Y)
        (B.vmul g g' h' X' Y'))]
    rw [← cancel_epi ((F.row p r (g.trans g')).μ h h' _ _).hom,
      ← cancel_epi ((B.row p r (g.trans g')).mulIso h h'
        (F.vμ g g' h (((F.row p q g).invApp i j h).obj X) (((F.row q r g').invApp i j h).obj Y))
        (F.vμ g g' h' (((F.row p q g).invApp j l h').obj X')
          (((F.row q r g').invApp j l h').obj Y'))).hom,
      Collage.mulIso_hom, ← reassoc_of% (F.vμ_comp g g' h h' _ _ _ _), Iso.hom_inv_id_assoc,
      CollageProduct.map_comp, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
      ← reassoc_of% ((F.row p r (g.trans g')).μ_naturality h h' _ _), Iso.hom_inv_id_assoc,
      Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc, Category.assoc, Category.assoc,
      F.map_invvμ, F.map_invvμ, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
    exact ((B.vprod g g').interchange_naturality h h' _ _ _ _).symm
  vμ_unit {p q r} g g' i := by
    change _ ≫ (A.vprod g g').map le_rfl ((F.row p q g).invε i).hom
        ((F.row q r g').invε i).hom ≫ (F.invvμ g g' le_rfl _ _).hom =
      ((F.row p r (g.trans g')).invε i).hom ≫
        ((F.row p r (g.trans g')).invApp i i le_rfl).map _
    apply (F.box (g.trans g') le_rfl).map_injective
    rw [← cancel_mono ((F.row p r (g.trans g')).counitAt le_rfl _).hom]
    simp only [Functor.map_comp, Category.assoc]
    rw [F.map_invvμ, reassoc_of% (F.vμ_inv_naturality g g' le_rfl _ _), CollageProduct.map_comp,
      (F.row p q g).map_invε, (F.row q r g').map_invε,
      (F.row p r (g.trans g')).counit_naturality,
      reassoc_of% ((F.row p r (g.trans g')).map_invε i),
      ← cancel_epi ((F.row p r (g.trans g')).ε i).hom,
      ← reassoc_of% (F.vμ_unit g g' i), Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
      CollageProduct.map_comp, Iso.hom_inv_id, Iso.hom_inv_id, CollageProduct.map_id,
      Category.comp_id]
  vε_comp p {i j l} h h' := by
    change _ ≫ (F.invvε p (h.trans h')).hom =
      (A.row p p le_rfl).mulHom h h' (F.invvε p h).hom (F.invvε p h').hom ≫
        ((F.row p p le_rfl).invμ h h' _ _).hom ≫
          ((F.row p p le_rfl).invApp i l (h.trans h')).map _
    apply (F.box le_rfl (h.trans h')).map_injective
    rw [← cancel_mono ((F.row p p le_rfl).counitAt (h.trans h') _).hom]
    simp only [Functor.map_comp, Category.assoc]
    rw [F.map_invvε, (F.row p p le_rfl).counit_naturality,
      reassoc_of% (F.map_invμ_mulHom le_rfl h h' ((B.vpoint p).cell i j h)
        ((B.vpoint p).cell j l h')),
      ← cancel_epi ((F.row p p le_rfl).μ h h' _ _).hom,
      ← cancel_epi ((B.row p p le_rfl).mulIso h h' (F.vε p h) (F.vε p h')).hom,
      Collage.mulIso_hom, ← reassoc_of% (F.vε_comp p h h'), Iso.hom_inv_id, Category.comp_id,
      ← reassoc_of% ((F.row p p le_rfl).μ_naturality h h' _ _), Iso.hom_inv_id_assoc,
      Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc, Category.assoc, Category.assoc,
      F.map_invvε, F.map_invvε, Iso.hom_inv_id, Iso.hom_inv_id, Collage.mulHom_id,
      Category.id_comp]
  vε_unit p i := by
    change _ ≫ (F.invvε p le_rfl).hom =
      ((F.row p p le_rfl).invε i).hom ≫ ((F.row p p le_rfl).invApp i i le_rfl).map _
    apply (F.box le_rfl le_rfl).map_injective
    rw [← cancel_mono ((F.row p p le_rfl).counitAt le_rfl _).hom]
    simp only [Functor.map_comp, Category.assoc]
    rw [F.map_invvε, (F.row p p le_rfl).counit_naturality,
      reassoc_of% ((F.row p p le_rfl).map_invε i),
      ← cancel_epi ((F.row p p le_rfl).ε i).hom, ← reassoc_of% (F.vε_unit p i), Iso.hom_inv_id,
      Category.comp_id, Iso.hom_inv_id_assoc]

/-- The inverse of a restriction is the restriction of the inverse. -/
theorem inverse_restrict {P' Q' : Type} [Preorder P'] [Preorder Q'] (f : P' →o P) (e : Q' →o Q)
    [∀ p q g i j h, (((F.restrict f e).row p q g).app i j h).IsEquivalence] :
    F.inverse.restrict f e = (F.restrict f e).inverse := rfl

instance (p q : Q) (g : p ≤ q) (i j : P) (h : i ≤ j) :
    ((F.inverse.row p q g).app i j h).IsEquivalence :=
  inferInstanceAs ((F.row p q g).app i j h).inv.IsEquivalence

/-- The inverse composed after the morphism is isomorphic to the identity. -/
def compInverse : F.comp F.inverse ≅ PlaneHom.id A :=
  isoMk
    { app := fun p q g ↦ (F.row p q g).compInverse.hom
      vμ_comm := fun {_ _ _} g g' {i j} h X Y ↦
        ((F.col i j h).compInverse.hom.μ_comm g g' X Y).trans (Category.assoc _ _ _).symm
      vε_comm := fun p {i j} h ↦ (F.col i j h).compInverse.hom.ε_comm p }
    fun p q g ↦ (F.row p q g).compInverse.isIso_hom

/-- The inverse composed before the morphism is isomorphic to the identity. -/
def inverseComp : F.inverse.comp F ≅ PlaneHom.id B :=
  isoMk
    { app := fun p q g ↦ (F.row p q g).inverseComp.hom
      vμ_comm := fun {_ _ _} g g' {i j} h X Y ↦
        ((F.col i j h).inverseComp.hom.μ_comm g g' X Y).trans (Category.assoc _ _ _).symm
      vε_comm := fun p {i j} h ↦ (F.col i j h).inverseComp.hom.ε_comm p }
    fun p q g ↦ (F.row p q g).inverseComp.isIso_hom

end PlaneHom

end BraidedDualizability.BrTensModel

end
