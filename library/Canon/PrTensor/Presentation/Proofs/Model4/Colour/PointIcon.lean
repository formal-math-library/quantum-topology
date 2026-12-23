import Canon.PrTensor.Presentation.Proofs.Model.SingleColour
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.IconExtension
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.UnitHom

/-!
# Icons of morphisms of grids on one colour from icons at the point

Icons between morphisms of grids of planes are the icons between their morphisms of planes at the
point, strictly compatibly with restriction; those invertible on degenerate boxes correspond.

## Main definitions

* `BraidedDualizability.BrTensModel.GridHom.ofPoint`: the icon with a given component at the
  point;
* `BraidedDualizability.BrTensModel.GridHom.ofPointIso`: the same for isomorphisms.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P']
  [Preorder Q'] {A B : Plane k P Q}

namespace GridHom

variable {F G : GridHom (GridData.ofPlane A) (GridData.ofPlane B)}

/-- The icon with a given component at the point. -/
def ofPoint (η : F.hom (fullColour 1) ⟶ G.hom (fullColour 1)) : F ⟶ G :=
  (atPoint A B).preimage η

/-- The isomorphism with a given component at the point. -/
def ofPointIso (η : F.hom (fullColour 1) ≅ G.hom (fullColour 1)) : F ≅ G :=
  (atPoint A B).preimageIso η

/-- The component at the point is the given one. -/
theorem ofPoint_app (η : F.hom (fullColour 1) ⟶ G.hom (fullColour 1)) :
    (ofPoint η).app (fullColour 1) = η :=
  (atPoint A B).map_preimage η

/-- The component at the point of the isomorphism is the given one. -/
theorem ofPointIso_app (η : F.hom (fullColour 1) ≅ G.hom (fullColour 1)) :
    (ofPointIso η).hom.app (fullColour 1) = η.hom :=
  (atPoint A B).map_preimage η.hom

/-- Icons with the same component at the point are equal. -/
theorem ext_atPoint {η θ : F ⟶ G} (w : η.app (fullColour 1) = θ.app (fullColour 1)) : η = θ :=
  (atPoint A B).map_injective w

/-- Isomorphisms with the same component at the point are equal. -/
theorem iso_ext_atPoint {η θ : F ≅ G}
    (w : η.hom.app (fullColour 1) = θ.hom.app (fullColour 1)) : η = θ :=
  Iso.ext (ext_atPoint w)

/-- The icon of an identity is the identity. -/
theorem ofPoint_id (F : GridHom (GridData.ofPlane A) (GridData.ofPlane B)) :
    ofPoint (𝟙 (F.hom (fullColour 1))) = 𝟙 F :=
  (atPoint A B).preimage_id

/-- The icon of a composite is the composite of the icons. -/
theorem ofPoint_comp {H : GridHom (GridData.ofPlane A) (GridData.ofPlane B)}
    (η : F.hom (fullColour 1) ⟶ G.hom (fullColour 1))
    (θ : G.hom (fullColour 1) ⟶ H.hom (fullColour 1)) :
    ofPoint (η ≫ θ) = ofPoint η ≫ ofPoint θ :=
  (atPoint A B).preimage_comp η θ

/-- An icon whose component at the point is invertible on degenerate boxes is so. -/
theorem isIsoDiag_of_atPoint (hA : A.IsMorita) {η : F ⟶ G}
    (w : PlaneHom.IsIsoDiag (η.app (fullColour 1))) : IsIsoDiag η :=
  isIsoDiag_of_single isSingleColour_one (GridData.isMorita_ofPlane hA) η fun _ ↦ w

/-- Icons between morphisms of grids which are those of planes are equal when their components at
the point are. -/
theorem heq_of_atPoint {A' B' : Plane k P Q} {L L' : GridData k 1 P Q}
    (hL : L = GridData.ofPlane A') (hL' : L' = GridData.ofPlane B') {F₁ G₁ : GridHom L L'}
    {F₂ G₂ : GridHom (GridData.ofPlane A') (GridData.ofPlane B')} (hF : HEq F₁ F₂)
    (hG : HEq G₁ G₂) {η : F₁ ⟶ G₁} {θ : F₂ ⟶ G₂}
    (w : HEq (η.app (fullColour 1)) (θ.app (fullColour 1))) : HEq η θ := by
  subst hL hL'
  cases eq_of_heq hF
  cases eq_of_heq hG
  exact heq_of_eq (ext_atPoint (eq_of_heq w))

/-- The icon of an icon of planes restricts to that of its restriction. -/
theorem pullback_ofPoint {F G : PlaneHom A B} (η : F ⟶ G) (f : P' →o P) (e : Q' →o Q) :
    HEq ((pullbackFunctor (ColourMap.id 1) f e).map (ofPoint (F := ofPlaneHom F)
        (G := ofPlaneHom G) η))
      (ofPoint (F := ofPlaneHom (F.restrict f e)) (G := ofPlaneHom (G.restrict f e))
        ((PlaneHom.restrictFunctor f e).map η)) :=
  heq_of_atPoint (GridData.pullback_id_ofPlane A f e) (GridData.pullback_id_ofPlane B f e)
    (pullback_ofPlaneHom F f e) (pullback_ofPlaneHom G f e) (heq_of_eq
      ((congrArg (PlaneHom.restrictFunctor f e).map (ofPoint_app (F := ofPlaneHom F)
        (G := ofPlaneHom G) η)).trans
        (ofPoint_app (F := ofPlaneHom (F.restrict f e)) (G := ofPlaneHom (G.restrict f e))
          ((PlaneHom.restrictFunctor f e).map η)).symm))

end GridHom

end BraidedDualizability.BrTensModel

end
