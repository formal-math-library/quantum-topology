import Canon.PrTensor.Presentation.Proofs.Model.CollageComposition
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.PlaneHomRows

/-!
# Morphisms between planes of centred collages come from morphisms of centred collages

A morphism between the planes of two centred collages that is trivialised on the two sides is
isomorphic to that of a morphism of centred collages, by an icon that restricts to the
trivialisations.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

/-- The cells of an isomorphism of morphisms of collages followed by an equality. -/
theorem trans_eqToIso_component {k : Type u} [Field k] {P : Type} [Preorder P]
    {B B' : TensModel.Collage k P} {G G' G'' : TensModel.CollageHom B B'} (e : G ≅ G')
    (w : G' = G'') (i j : P) (h : i ≤ j) :
    (e ≪≫ eqToIso w).hom.app i j h = e.hom.app i j h ≫
      eqToHom (congrArg (fun K : TensModel.CollageHom B B' ↦ K.app i j h) w) :=
  congrArg (_ ≫ ·) (TensModel.CollageHom.eqToHom_component w i j h)

namespace CentredCollage

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M N : CentredCollage k Q A.Obj A'.Obj} {F : PlaneHom M.toPlane N.toPlane}
  (e₀ : SourceTrivialisation F) (e₁ : TargetTrivialisation F)

attribute [local instance] cellLeftAction cellRightAction cellBimodule cellCocontinuous

/-- The bimodule functor on a cell of the morphism of centred collages is that of the morphism
of planes. -/
theorem rowBimHom_ofPlaneHom (p q : Q) (g : p ≤ q) :
    (ofPlaneHom e₀ e₁).rowBimHom p q g = planeHomBimHom e₀ e₁ g := by
  have hl : (fun a X ↦ (planeHomLeft e₀ e₁).compat.actLeft g a X) = planeHomActLeft e₀ g :=
    funext fun a ↦ funext fun X ↦ (planeHomLeft e₀ e₁).actLeft_compat g a X
  have hr : (fun X b ↦ (planeHomRight e₀ e₁).compat.actRight g X b) = planeHomActRight e₁ g :=
    funext fun X ↦ funext fun b ↦ (planeHomRight e₀ e₁).actRight_compat g X b
  refine ObjectProperty.FullSubcategory.ext ?_
  simp only [Hom.rowBimHom, planeHomBimHom, Collage.toBimHom, Collage.toBimoduleFunctor,
    Hom.cellLeftLinear, Hom.cellRightLinear]
  congr 2

/-- The bimodule functor of the morphism of planes on a row, as a morphism of rows of the
planes. -/
abbrev rowEdgeMap (p q : Q) (g : p ≤ q) :
    TensModel.CollageHom (M.toPlane.row p q g) (N.toPlane.row p q g) :=
  Collage.edgeMap (planeHomBimHom e₀ e₁ g)

/-- It is the row of the morphism of planes of centred collages. -/
theorem rowEdgeMap_eq (p q : Q) (g : p ≤ q) :
    rowEdgeMap e₀ e₁ p q g = (ofPlaneHom e₀ e₁).toPlaneHom.row p q g :=
  congrArg Collage.edgeMap (rowBimHom_ofPlaneHom e₀ e₁ p q g).symm

/-- The comparison on a row with its bimodule functor, between rows of planes. -/
def rowEndsIso (p q : Q) (g : p ≤ q) : F.row p q g ≅ rowEdgeMap e₀ e₁ p q g :=
  Collage.endsIso (F.row p q g) (rowSource e₀ g) (rowTarget e₁ g)

/-- Its cells: the trivialisations on the sides, identities between. -/
theorem rowEndsIso_app (p q : Q) (g : p ≤ q) (i j : Fin 2) (h : i ≤ j) :
    (rowEndsIso e₀ e₁ p q g).hom.app i j h =
      Collage.endsIconApp (F.row p q g) (rowSource e₀ g) (rowTarget e₁ g) i j h :=
  rfl

/-- The comparison on a row. -/
def rowHomIso (p q : Q) (g : p ≤ q) : F.row p q g ≅ (ofPlaneHom e₀ e₁).toPlaneHom.row p q g :=
  rowEndsIso e₀ e₁ p q g ≪≫ eqToIso (rowEdgeMap_eq e₀ e₁ p q g)

/-- Its cells are those of the comparison with the bimodule functor, up to the equality. -/
theorem rowHomIso_comp (p q : Q) (g : p ≤ q) (i j : Fin 2) (h : i ≤ j) :
    (rowHomIso e₀ e₁ p q g).hom.app i j h =
      (rowEndsIso e₀ e₁ p q g).hom.app i j h ≫
        eqToHom (congrArg
          (fun K : TensModel.CollageHom (M.toPlane.row p q g) (N.toPlane.row p q g) ↦ K.app i j h)
          (rowEdgeMap_eq e₀ e₁ p q g)) :=
  trans_eqToIso_component (rowEndsIso e₀ e₁ p q g) (rowEdgeMap_eq e₀ e₁ p q g) i j h

/-- The cells of the comparison: the trivialisations on the sides, identities between. -/
theorem rowHomIso_app (p q : Q) (g : p ≤ q) (i j : Fin 2) (h : i ≤ j) :
    (rowHomIso e₀ e₁ p q g).hom.app i j h =
      Collage.endsIconApp (F.row p q g) (rowSource e₀ g) (rowTarget e₁ g) i j h :=
  (rowHomIso_comp e₀ e₁ p q g i j h).trans
    ((congrArg (· ≫ _) (rowEndsIso_app e₀ e₁ p q g i j h)).trans (Category.comp_id _))

/-- The cell of the comparison at the first side is the trivialisation there. -/
theorem rowHomIso_app_source (p q : Q) (g : p ≤ q) (h : (0 : Fin 2) ≤ 0) :
    (rowHomIso e₀ e₁ p q g).hom.app 0 0 h = (e₀.inv.app p q g).app 0 0 le_rfl :=
  rowHomIso_app e₀ e₁ p q g 0 0 h

/-- The cell of the comparison at the second side is the trivialisation there. -/
theorem rowHomIso_app_target (p q : Q) (g : p ≤ q) (h : (1 : Fin 2) ≤ 1) :
    (rowHomIso e₀ e₁ p q g).hom.app 1 1 h = (e₁.inv.app p q g).app 0 0 le_rfl :=
  rowHomIso_app e₀ e₁ p q g 1 1 h

/-- A morphism of planes trivialised on the sides is that of the morphism of centred collages. -/
def toPlaneHomIcon : F ⟶ (ofPlaneHom e₀ e₁).toPlaneHom where
  app p q g := (rowHomIso e₀ e₁ p q g).hom
  vμ_comm {p q r} g g' {i j} h X Y := by
    simp only [rowHomIso_app]
    obtain rfl | rfl := (by omega : i = 0 ∨ i = 1) <;>
      obtain rfl | rfl := (by omega : j = 0 ∨ j = 1) <;> (try exact absurd h (by decide))
    · exact e₀.inv.vμ_comm g g' (i := 0) (j := 0) le_rfl X Y
    · change (F.vμ g g' h X Y).hom ≫ 𝟙 _ = (N.toPlane.vprod g g').map h (𝟙 _) (𝟙 _) ≫ _
      rw [CollageProduct.map_id, Category.comp_id]
      exact (Category.id_comp _).symm
    · exact e₁.inv.vμ_comm g g' (i := 0) (j := 0) le_rfl X Y
  vε_comm p {i j} h := by
    simp only [rowHomIso_app]
    obtain rfl | rfl := (by omega : i = 0 ∨ i = 1) <;>
      obtain rfl | rfl := (by omega : j = 0 ∨ j = 1) <;> (try exact absurd h (by decide))
    · exact e₀.inv.vε_comm p (i := 0) (j := 0) le_rfl
    · exact Category.comp_id _
    · exact e₁.inv.vε_comm p (i := 0) (j := 0) le_rfl

end CentredCollage

end BraidedDualizability.BrTensModel

end
