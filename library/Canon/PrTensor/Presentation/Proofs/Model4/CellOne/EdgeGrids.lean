import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.EdgeExhaustion
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectGrids

/-!
# The grids of central algebras

Every grid with canonical units on one colour and an edge between the grids of two braided tensor
categories is compared with that of a central algebra by an equivalence which is the identity at
the ends.

## Main results

* `BraidedDualizability.BrTensModel.GridData.HasCanonicalUnits.exists_gridHom_onePlane`.
-/

noncomputable section

open Canon CategoryTheory Simplicial

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

namespace GridData

/-- Every grid on one colour and an edge with canonical units between those of two braided tensor
categories maps to that of a central algebra by an equivalence which is the identity at the
ends. -/
theorem HasCanonicalUnits.exists_gridHom_onePlane {L : GridData k 1 (Fin 2) (Fin 1)}
    (hL : L.HasCanonicalUnits)
    {X Y : PrTensor.BrTensCat k}
    (hl : L.pullback (ColourMap.id 1) (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id =
      ofPlane (objPlane X (Fin 1)))
    (hr : L.pullback (ColourMap.id 1) (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id =
      ofPlane (objPlane Y (Fin 1))) :
    ∃ (C : PrTensor.CentralAlg X Y) (F : GridHom L (ofPlane (onePlane C))),
      (∀ S p q g i j h, (((F.hom S).row p q g).app i j h).IsEquivalence) ∧
        HEq (F.pullback (ColourMap.id 1) (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id)
          (GridHom.id (ofPlane (objPlane X (Fin 1)))) ∧
        HEq (F.pullback (ColourMap.id 1) (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id)
          (GridHom.id (ofPlane (objPlane Y (Fin 1)))) := by
  obtain ⟨A, rfl⟩ : ∃ A : Plane k (Fin 2) (Fin 1), L = ofPlane A :=
    ⟨_, hL.ext_plane (hasCanonicalUnits_ofPlane _) rfl⟩
  have side {Z : PrTensor.BrTensCat k} {f : Fin 1 →o Fin 2}
      (h : (ofPlane A).pullback (ColourMap.id 1) f OrderHom.id = ofPlane (objPlane Z (Fin 1))) :
      A.restrict f OrderHom.id = objPlane Z (Fin 1) :=
    congrArg (fun G : GridData k 1 (Fin 1) (Fin 1) ↦ G.plane (fullColour 1)) h
  obtain ⟨C, F, hF, hFl, hFr⟩ := exists_planeHom_onePlane A (side hl) (side hr)
  have pull {Z : PrTensor.BrTensCat k} {f : Fin 1 →o Fin 2}
      (hA : A.restrict f OrderHom.id = objPlane Z (Fin 1))
      (hB : (onePlane C).restrict f OrderHom.id = objPlane Z (Fin 1))
      (h : HEq (F.restrict f OrderHom.id) (PlaneHom.id (objPlane Z (Fin 1)))) :
      HEq ((GridHom.ofPlaneHom F).pullback (ColourMap.id 1) f OrderHom.id)
        (GridHom.id (ofPlane (objPlane Z (Fin 1)))) := by
    refine (GridHom.pullback_ofPlaneHom F f OrderHom.id).trans ?_
    have key : ∀ {A' B' : Plane k (Fin 1) (Fin 1)} (G : PlaneHom A' B'),
        A' = objPlane Z (Fin 1) → B' = objPlane Z (Fin 1) →
        HEq G (PlaneHom.id (objPlane Z (Fin 1))) →
        HEq (GridHom.ofPlaneHom G) (GridHom.id (ofPlane (objPlane Z (Fin 1)))) := by
      rintro _ _ G rfl rfl hG
      rw [eq_of_heq hG, GridHom.ofPlaneHom_id]
    exact key _ hA hB h
  exact ⟨C, GridHom.ofPlaneHom F, GridHom.isEquivalence_box_of_fullColour
    (hasCanonicalUnits_ofPlane _) (hasCanonicalUnits_ofPlane _) _ hF,
    pull (side hl) (onePlane_source C) hFl, pull (side hr) (onePlane_target C) hFr⟩

end GridData

end BraidedDualizability.BrTensModel

end
