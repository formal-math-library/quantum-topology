import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlaneObj
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PointIcon
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.HomStrings

/-!
# Morphisms of planes as strings of length one in the diagram of Morita grids

A morphism of Morita planes gives a string of length one between their objects, strictly
compatibly with restriction and constant for an identity; an icon invertible on degenerate boxes
gives a morphism of these strings. All morphisms between such strings are of this form, for a
unique icon.

## Main definitions

* `BraidedDualizability.BrTensModel.planeHomObj`: the string of a morphism of planes;
* `BraidedDualizability.BrTensModel.planeIconHom`: the morphism of strings of an icon.
-/

noncomputable section

open CategoryTheory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridCondition

universe u

variable {k : Type u} [Field k] {p q p' q' : ℕ}
  {A B : Plane k (Fin (p + 1)) (Fin (q + 1))}

/-- The string of length one of a morphism of Morita planes. -/
def planeHomObj (F : PlaneHom A B) (hA : A.IsMorita) (hB : B.IsMorita) :
    (moritaGrids k).cat 1 p q 1 :=
  homString (moritaGridCondition.ofPlane A hA) (moritaGridCondition.ofPlane B hB)
    (GridHom.ofPlaneHom F)

/-- Equal morphisms between equal planes have equal strings. -/
theorem planeHomObj_congr {A' B' : Plane k (Fin (p + 1)) (Fin (q + 1))} (hAA : A = A')
    (hBB : B = B') {F : PlaneHom A B} {F' : PlaneHom A' B'} (h : HEq F F') (hA : A.IsMorita)
    (hB : B.IsMorita) (hA' : A'.IsMorita) (hB' : B'.IsMorita) :
    planeHomObj F hA hB = planeHomObj F' hA' hB' := by
  subst hAA hBB
  rw [eq_of_heq h]

/-- The string of an identity is the object of the plane. -/
theorem planeHomObj_id (hA : A.IsMorita) :
    planeHomObj (PlaneHom.id A) hA hA = planeObj A hA 1 :=
  (congrArg (homString (moritaGridCondition.ofPlane A hA) (moritaGridCondition.ofPlane A hA))
    (GridHom.ofPlaneHom_id A)).trans (homString_id _)

variable (F : PlaneHom A B) (hA : A.IsMorita) (hB : B.IsMorita)

/-- The string of a morphism starts at the object of its source. -/
theorem restrS_planeHomObj_source :
    ((moritaGrids k).restrS 1 p q (SimplexCategory.δ 1)).obj (planeHomObj F hA hB) =
      planeObj A hA :=
  GridCondition.restrS_homString_source _

/-- The string of a morphism ends at the object of its target. -/
theorem restrS_planeHomObj_target :
    ((moritaGrids k).restrS 1 p q (SimplexCategory.δ 0)).obj (planeHomObj F hA hB) =
      planeObj B hB :=
  GridCondition.restrS_homString_target _

/-- The string of a morphism restricts in the first direction to that of the restricted
morphism. -/
theorem restrP_planeHomObj (f : (⦋p'⦌ : SimplexCategory) ⟶ ⦋p⦌) :
    ((moritaGrids k).restrP 1 f q 1).obj (planeHomObj F hA hB) =
      planeHomObj (F.restrict f.toOrderHom OrderHom.id) (hA.restrict _ _) (hB.restrict _ _) :=
  GridCondition.restrP_homString_eq (L := moritaGridCondition.ofPlane A hA)
    (L' := moritaGridCondition.ofPlane B hB) f (GridHom.ofPlaneHom F)
    (M := moritaGridCondition.ofPlane (A.restrict f.toOrderHom OrderHom.id) (hA.restrict _ _))
    (M' := moritaGridCondition.ofPlane (B.restrict f.toOrderHom OrderHom.id) (hB.restrict _ _))
    (G := GridHom.ofPlaneHom (F.restrict f.toOrderHom OrderHom.id))
    (moritaGridCondition.pullback_ofPlane A hA f.toOrderHom OrderHom.id)
    (moritaGridCondition.pullback_ofPlane B hB f.toOrderHom OrderHom.id)
    (GridHom.pullback_ofPlaneHom F f.toOrderHom OrderHom.id)

/-- The string of a morphism restricts in the second direction to that of the restricted
morphism. -/
theorem restrQ_planeHomObj (f : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌) :
    ((moritaGrids k).restrQ 1 p f 1).obj (planeHomObj F hA hB) =
      planeHomObj (F.restrict OrderHom.id f.toOrderHom) (hA.restrict _ _) (hB.restrict _ _) :=
  GridCondition.restrQ_homString_eq (L := moritaGridCondition.ofPlane A hA)
    (L' := moritaGridCondition.ofPlane B hB) f (GridHom.ofPlaneHom F)
    (M := moritaGridCondition.ofPlane (A.restrict OrderHom.id f.toOrderHom) (hA.restrict _ _))
    (M' := moritaGridCondition.ofPlane (B.restrict OrderHom.id f.toOrderHom) (hB.restrict _ _))
    (G := GridHom.ofPlaneHom (F.restrict OrderHom.id f.toOrderHom))
    (moritaGridCondition.pullback_ofPlane A hA OrderHom.id f.toOrderHom)
    (moritaGridCondition.pullback_ofPlane B hB OrderHom.id f.toOrderHom)
    (GridHom.pullback_ofPlaneHom F OrderHom.id f.toOrderHom)

/-- A morphism restricting to an identity gives a face constant along the lengths of strings. -/
theorem restrP_planeHomObj_eq (f : (⦋p'⦌ : SimplexCategory) ⟶ ⦋p⦌)
    {C : Plane k (Fin (p' + 1)) (Fin (q + 1))} (hC : C.IsMorita)
    (hAC : A.restrict f.toOrderHom OrderHom.id = C) (hBC : B.restrict f.toOrderHom OrderHom.id = C)
    (h : HEq (F.restrict f.toOrderHom OrderHom.id) (PlaneHom.id C)) :
    ((moritaGrids k).restrP 1 f q 1).obj (planeHomObj F hA hB) = planeObj C hC 1 :=
  (restrP_planeHomObj F hA hB f).trans
    ((planeHomObj_congr hAC hBC h _ _ hC hC).trans (planeHomObj_id hC))

/-- The same in the second direction. -/
theorem restrQ_planeHomObj_eq (f : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌)
    {C : Plane k (Fin (p + 1)) (Fin (q' + 1))} (hC : C.IsMorita)
    (hAC : A.restrict OrderHom.id f.toOrderHom = C) (hBC : B.restrict OrderHom.id f.toOrderHom = C)
    (h : HEq (F.restrict OrderHom.id f.toOrderHom) (PlaneHom.id C)) :
    ((moritaGrids k).restrQ 1 p f 1).obj (planeHomObj F hA hB) = planeObj C hC 1 :=
  (restrQ_planeHomObj F hA hB f).trans
    ((planeHomObj_congr hAC hBC h _ _ hC hC).trans (planeHomObj_id hC))

variable {F} {F' F'' : PlaneHom A B}

/-- The morphism of strings of an icon of morphisms of planes invertible on degenerate boxes. -/
def planeIconHom (η : F ⟶ F') (hη : PlaneHom.IsIsoDiag η) :
    planeHomObj F hA hB ⟶ planeHomObj F' hA hB :=
  homStringMap (L := moritaGridCondition.ofPlane A hA) (L' := moritaGridCondition.ofPlane B hB)
    (GridHom.ofPoint (F := GridHom.ofPlaneHom F) (G := GridHom.ofPlaneHom F') η)
    (GridHom.isIsoDiag_of_atPoint hA ((GridHom.ofPoint_app (F := GridHom.ofPlaneHom F)
      (G := GridHom.ofPlaneHom F') η).symm ▸ hη))

/-- The morphism of an identity is the identity. -/
theorem planeIconHom_id :
    planeIconHom hA hB (𝟙 F) (PlaneHom.isIsoDiag_id F) = 𝟙 (planeHomObj F hA hB) := by
  refine Eq.trans ?_ (homStringMap_id _)
  unfold planeIconHom
  congr 1
  exact GridHom.ofPoint_id _

/-- The morphism of a composite is the composite. -/
theorem planeIconHom_comp (η : F ⟶ F') (θ : F' ⟶ F'') (hη : PlaneHom.IsIsoDiag η)
    (hθ : PlaneHom.IsIsoDiag θ) :
    planeIconHom hA hB (η ≫ θ) (hη.comp hθ) =
      planeIconHom hA hB η hη ≫ planeIconHom hA hB θ hθ := by
  refine Eq.trans ?_ (homStringMap_comp (C := moritaGridCondition k) _ _ _ _)
  unfold planeIconHom
  congr 1
  exact GridHom.ofPoint_comp (F := GridHom.ofPlaneHom F) (G := GridHom.ofPlaneHom F')
    (H := GridHom.ofPlaneHom F'') η θ

/-- Every morphism between strings of morphisms of planes is that of a unique icon. -/
theorem existsUnique_planeIconHom (v : planeHomObj F hA hB ⟶ planeHomObj F' hA hB) :
    ∃! η : {η : F ⟶ F' // PlaneHom.IsIsoDiag η}, v = planeIconHom hA hB η.1 η.2 := by
  obtain ⟨⟨θ, hθ⟩, rfl, huniq⟩ := exists_homStringMap_eq v
  refine ⟨⟨θ.app (fullColour 1), hθ _⟩, ?_, fun ⟨η, hη⟩ e ↦ Subtype.ext ?_⟩
  · unfold planeIconHom
    congr 1
    exact GridHom.ext_atPoint (GridHom.ofPoint_app _).symm
  · have he := huniq ⟨GridHom.ofPoint (F := GridHom.ofPlaneHom F) (G := GridHom.ofPlaneHom F') η,
      GridHom.isIsoDiag_of_atPoint hA ((GridHom.ofPoint_app (F := GridHom.ofPlaneHom F)
        (G := GridHom.ofPlaneHom F') η).symm ▸ hη)⟩ e
    exact (GridHom.ofPoint_app (F := GridHom.ofPlaneHom F)
      (G := GridHom.ofPlaneHom F') η).symm.trans
      (congrArg (fun t ↦ t.1.app (fullColour 1)) he)

end BraidedDualizability.BrTensModel
