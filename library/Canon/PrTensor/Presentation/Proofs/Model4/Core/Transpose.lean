import Canon.PrTensor.Presentation.Proofs.Model4.Core.Plane

/-!
# The transpose of a plane

The boxes of a plane on `P` and `Q` also form a plane on `Q` and `P`: the columns become the rows,
composition along `P` becomes the product of the collages and the interchange is inverted.
Transposing twice gives the plane back, and transposition commutes strictly with restriction.

## Main definitions

* `BraidedDualizability.BrTensModel.Plane.colProd`: composition along `P` as a product of columns.
* `BraidedDualizability.BrTensModel.Plane.colPoint`: the units along `P` as points of columns.
* `BraidedDualizability.BrTensModel.Plane.transpose`: the transposed plane.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace Transpose

variable {C : Type*} [Category C]

/-- A commuting square with two invertible sides, read backwards. -/
theorem inv_square {a b c d : C} (α : a ≅ b) (β : c ≅ d) {f : a ⟶ c} {g : b ⟶ d}
    (w : f ≫ β.hom = α.hom ≫ g) : g ≫ β.inv = α.inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, w, Iso.inv_hom_id_assoc]

/-- A commuting hexagon with four invertible sides, read backwards. -/
theorem inv_hexagon {a b c d e f : C} (α : a ≅ b) (γ : e ≅ f) (β : b ≅ c) (δ : f ≅ d) {A : c ⟶ d}
    {M : a ⟶ e} (w : α.hom ≫ β.hom ≫ A = M ≫ γ.hom ≫ δ.hom) :
    β.inv ≫ α.inv ≫ M = A ≫ δ.inv ≫ γ.inv := by
  rw [Iso.inv_comp_eq, Iso.inv_comp_eq, reassoc_of% w]
  simp

/-- A commuting pentagon with two invertible sides, read backwards. -/
theorem inv_pentagon {a b c d : C} (α : a ≅ b) (β : b ≅ c) {A : c ⟶ d} {M : a ⟶ d}
    (w : α.hom ≫ β.hom ≫ A = M) : β.inv ≫ α.inv ≫ M = A := by
  simp [← w]

/-- Evaluation of a bifunctor on a morphism and an identity. -/
theorem bimap_id_right {D E : Type*} [Category D] [Category E] (Φ : C ⥤ D ⥤ E) {X X' : C}
    (f : X ⟶ X') (Y : D) : bimap Φ f (𝟙 Y) = (Φ.map f).app Y := by
  simp [bimap]

/-- Evaluation of a bifunctor on an identity and a morphism. -/
theorem bimap_id_left {D E : Type*} [Category D] [Category E] (Φ : C ⥤ D ⥤ E) (X : C) {Y Y' : D}
    (g : Y ⟶ Y') : bimap Φ (𝟙 X) g = (Φ.obj X).map g := by
  simp [bimap]

end Transpose

open Transpose (inv_square inv_hexagon inv_pentagon bimap_id_left bimap_id_right)

namespace Plane

variable {k : Type u} [Field k] {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P']
  [Preorder Q'] (A : Plane k P Q)

/-- Composition along `P` as a product of the columns; its exchange inverts the interchange. -/
def colProd {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    CollageProduct (A.col i j h) (A.col j l h') (A.col i l (h.trans h')) where
  functor p q g := (A.row p q g).comp h h'
  cocontinuous_left p q g := (A.row p q g).cocontinuous_left h h'
  cocontinuous_right p q g := (A.row p q g).cocontinuous_right h h'
  interchange g g' X Y X' Y' := ((A.vprod g g').interchange h h' X X' Y Y').symm
  unitIso p := ((A.vpoint p).compIso h h').symm
  interchange_naturality g g' _ _ f _ _ f₁ _ _ f' _ _ f₁' :=
    inv_square _ _ ((A.vprod g g').interchange_naturality h h' f f' f₁ f₁')
  interchange_assoc g g' g'' X Y X' Y' X'' Y'' := by
    have := inv_hexagon _ _ ((A.vprod (g.trans g') g'').mapIso _
          ((A.vprod g g').interchange h h' X X' Y Y') (Iso.refl _))
        ((A.vprod g (g'.trans g'')).mapIso _ (Iso.refl _)
          ((A.vprod g' g'').interchange h h' X' X'' Y' Y''))
        (A.vassoc_comp g g' g'' h h' X X' X'' Y Y' Y'')
    simp [CollageProduct.map, CollageProduct.mapIso, bimap] at this
    exact this
  interchange_lu g X Y := by
    have := inv_pentagon _ ((A.vprod le_rfl g).mapIso _ ((A.vpoint _).compIso h h') (Iso.refl _))
      (A.vleftUnitor_comp g h h' X Y)
    simp [CollageProduct.map, CollageProduct.mapIso, bimap] at this
    exact this
  interchange_ru g X Y := by
    have := inv_pentagon _ ((A.vprod g le_rfl).mapIso _ (Iso.refl _) ((A.vpoint _).compIso h h'))
      (A.vrightUnitor_comp g h h' X Y)
    simp [CollageProduct.map, CollageProduct.mapIso, bimap] at this
    exact this

/-- The units along `P` as a point of a column over one point of `P`. -/
def colPoint (i : P) : CollagePoint (A.col i i le_rfl) where
  cell p q g := (A.row p q g).unit i
  compIso g g' := ((A.vprod g g').unitIso i).symm
  unitIso p := ((A.vpoint p).unitIso i).symm
  compIso_assoc g g' g'' := by
    have := inv_hexagon ((A.vprod (g.trans g') g'').unitIso i)
      ((A.vprod g (g'.trans g'')).unitIso i)
      ((A.vprod (g.trans g') g'').mapIso _ ((A.vprod g g').unitIso i) (Iso.refl _))
      ((A.vprod g (g'.trans g'')).mapIso _ (Iso.refl _) ((A.vprod g' g'').unitIso i))
      (M := 𝟙 _) ((A.vassoc_unit g g' g'' i).trans (Category.id_comp _).symm)
    simp [CollageProduct.map, CollageProduct.mapIso, bimap] at this
    exact this
  compIso_lu g := by
    have := inv_pentagon ((A.vprod le_rfl g).unitIso i)
      ((A.vprod le_rfl g).mapIso _ ((A.vpoint _).unitIso i) (Iso.refl _)) (A.vleftUnitor_unit g i)
    simp [CollageProduct.map, CollageProduct.mapIso, bimap] at this
    exact this
  compIso_ru g := by
    have := inv_pentagon ((A.vprod g le_rfl).unitIso i)
      ((A.vprod g le_rfl).mapIso _ (Iso.refl _) ((A.vpoint _).unitIso i)) (A.vrightUnitor_unit g i)
    simp [CollageProduct.map, CollageProduct.mapIso, bimap] at this
    exact this

/-- The plane with the two directions exchanged. -/
def transpose : Plane k Q P where
  row := A.col
  vprod := A.colProd
  vpoint := A.colPoint
  vassoc h h' h'' _ _ g := (A.row _ _ g).assoc h h' h''
  vassoc_naturality_left h h' h'' _ _ g := (A.row _ _ g).assoc_naturality_left h h' h''
  vassoc_naturality_middle h h' h'' _ _ g := (A.row _ _ g).assoc_naturality_middle h h' h''
  vassoc_naturality_right h h' h'' _ _ g := (A.row _ _ g).assoc_naturality_right h h' h''
  vleftUnitor h _ _ g := (A.row _ _ g).leftUnitor h
  vrightUnitor h _ _ g := (A.row _ _ g).rightUnitor h
  vpentagon h h' h'' e _ _ g := (A.row _ _ g).pentagon h h' h'' e
  vtriangle h h' _ _ g := (A.row _ _ g).triangle h h'
  vassoc_comp h h' h'' _ _ _ g g' X Y Z X' Y' Z' := by
    have := inv_hexagon
      ((A.row _ _ (g.trans g')).mulIso _ h'' ((A.vprod g g').interchange h h' X X' Y Y')
        (Iso.refl _))
      ((A.row _ _ (g.trans g')).mulIso h _ (Iso.refl _)
        ((A.vprod g g').interchange h' h'' Y Y' Z Z'))
      ((A.vprod g g').interchange (h.trans h') h'' _ _ Z Z')
      ((A.vprod g g').interchange h (h'.trans h'') X X' _ _)
      (M := ((A.row _ _ (g.trans g')).assoc h h' h'' _ _ _).hom)
      (by simpa [Collage.mulIso, Collage.mulHom, Collage.mulLeft, Collage.mulRight, Collage.lu,
        Collage.ru, bimap] using (A.vprod g g').interchange_assoc h h' h'' X X' Y Y' Z Z')
    simp [Collage.mulIso, Collage.mulHom, Collage.mulLeft, Collage.mulRight] at this
    simp only [CollageProduct.map, bimap_id_left, bimap_id_right]
    exact this.trans (Category.assoc _ _ _).symm
  vassoc_unit h h' h'' p := by
    have := inv_hexagon
      ((A.row p p le_rfl).mulIso _ h'' ((A.vpoint p).compIso h h') (Iso.refl _))
      ((A.row p p le_rfl).mulIso h _ (Iso.refl _) ((A.vpoint p).compIso h' h''))
      ((A.vpoint p).compIso (h.trans h') h'') ((A.vpoint p).compIso h (h'.trans h''))
      (A := 𝟙 _) (M := ((A.row p p le_rfl).assoc h h' h'' _ _ _).hom)
      (by simpa [Collage.mulIso, Collage.mulHom, Collage.mulLeft, Collage.mulRight, Collage.lu,
        Collage.ru, bimap] using (A.vpoint p).compIso_assoc h h' h'')
    simp [Collage.mulIso, Collage.mulHom, Collage.mulLeft, Collage.mulRight] at this
    simp only [CollageProduct.map, bimap_id_left, bimap_id_right]
    exact this
  vleftUnitor_comp h _ _ _ g g' X X' := by
    have := inv_pentagon
      ((A.row _ _ (g.trans g')).mulIso _ h ((A.vprod g g').unitIso _) (Iso.refl _))
      ((A.vprod g g').interchange le_rfl h _ _ X X')
      (by simpa [Collage.mulIso, Collage.mulHom, Collage.mulLeft, Collage.mulRight, Collage.lu,
        Collage.ru, bimap] using (A.vprod g g').interchange_lu h X X')
    simp [Collage.mulIso, Collage.mulHom, Collage.mulLeft, Collage.mulRight] at this
    simp only [CollageProduct.map, bimap_id_right]
    exact this
  vrightUnitor_comp h _ _ _ g g' X X' := by
    have := inv_pentagon
      ((A.row _ _ (g.trans g')).mulIso h _ (Iso.refl _) ((A.vprod g g').unitIso _))
      ((A.vprod g g').interchange h le_rfl X X' _ _)
      (by simpa [Collage.mulIso, Collage.mulHom, Collage.mulLeft, Collage.mulRight, Collage.lu,
        Collage.ru, bimap] using (A.vprod g g').interchange_ru h X X')
    simp [Collage.mulIso, Collage.mulHom, Collage.mulLeft, Collage.mulRight] at this
    simp only [CollageProduct.map, bimap_id_left]
    exact this
  vleftUnitor_unit h p := by
    have := inv_pentagon
      ((A.row p p le_rfl).mulIso _ h ((A.vpoint p).unitIso _) (Iso.refl _))
      ((A.vpoint p).compIso le_rfl h) (A := 𝟙 _)
      (by simpa [Collage.mulIso, Collage.mulHom, Collage.mulLeft, Collage.mulRight, Collage.lu,
        Collage.ru, bimap] using (A.vpoint p).compIso_lu h)
    simp [Collage.mulIso, Collage.mulHom, Collage.mulLeft, Collage.mulRight] at this
    simp only [CollageProduct.map, bimap_id_right]
    exact this
  vrightUnitor_unit h p := by
    have := inv_pentagon
      ((A.row p p le_rfl).mulIso h _ (Iso.refl _) ((A.vpoint p).unitIso _))
      ((A.vpoint p).compIso h le_rfl) (A := 𝟙 _)
      (by simpa [Collage.mulIso, Collage.mulHom, Collage.mulLeft, Collage.mulRight, Collage.lu,
        Collage.ru, bimap] using (A.vpoint p).compIso_ru h)
    simp [Collage.mulIso, Collage.mulHom, Collage.mulLeft, Collage.mulRight] at this
    simp only [CollageProduct.map, bimap_id_left]
    exact this

/-- Transposing twice gives the plane back. -/
theorem transpose_transpose : A.transpose.transpose = A := rfl

/-- Transposition commutes with restriction. -/
theorem transpose_restrict (f : P' →o P) (e : Q' →o Q) :
    (A.restrict f e).transpose = A.transpose.restrict e f := rfl

variable {A} in
/-- The transpose of a Morita plane is Morita. -/
theorem IsMorita.transpose (hA : A.IsMorita) : A.transpose.IsMorita where
  row := hA.col
  col := hA.row

end Plane

end BraidedDualizability.BrTensModel

end
