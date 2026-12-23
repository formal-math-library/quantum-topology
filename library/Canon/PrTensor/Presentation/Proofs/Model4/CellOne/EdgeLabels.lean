import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopLabels
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.EdgeGrids
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.Diagram
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.RelativeString

/-!
# Central algebras are all the edges between two objects

In the diagram of strings of Morita grids every edge between the objects of two braided tensor
categories is joined to that of a central algebra by an invertible string constant at both ends.

## Main results

* `BraidedDualizability.BrTensModel.moritaGridCondition.exists_one`: the edges are exhausted.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridDiagram

universe u

variable {k : Type u} [Field k]

namespace moritaGridCondition

/-- Every edge between the objects of two braided tensor categories is joined to that of a central
algebra by an invertible string which is constant at both ends. -/
theorem exists_one {X Y : PrTensor.BrTensCat k} (x : (moritaGrids k).cat 1 1 0 0)
    (hl : ((moritaGrids k).restrP 1 (SimplexCategory.δ 1) 0 0).obj x = objCell X)
    (hr : ((moritaGrids k).restrP 1 (SimplexCategory.δ 0) 0 0).obj x = objCell Y) :
    ∃ (C : PrTensor.CentralAlg X Y) (f : (moritaGrids k).cat 1 1 0 1),
      Universe.IsInvertibleString
          ((moritaGrids k).column (SegalGamma.mk 1) (op ⦋1⦌) (op ⦋0⦌)) f ∧
        ((moritaGrids k).restrS 1 1 0 (SimplexCategory.δ 1)).obj f = x ∧
        ((moritaGrids k).restrS 1 1 0 (SimplexCategory.δ 0)).obj f = oneCell C ∧
        ((moritaGrids k).restrP 1 (SimplexCategory.δ 1) 0 1).obj f =
          ((moritaGrids k).restrS 1 0 0 (SimplexCategory.σ 0)).obj (objCell X) ∧
        ((moritaGrids k).restrP 1 (SimplexCategory.δ 0) 0 1).obj f =
          ((moritaGrids k).restrS 1 0 0 (SimplexCategory.σ 0)).obj (objCell Y) := by
  obtain ⟨C, F, hF, hFl, hFr⟩ := (x.1 (0 : Fin 1)).2.2.exists_gridHom_onePlane
    (congrArg (fun w : (moritaGrids k).cat 1 0 0 0 ↦ (w.1 (0 : Fin 1)).1) hl)
    (congrArg (fun w : (moritaGrids k).cat 1 0 0 0 ↦ (w.1 (0 : Fin 1)).1) hr)
  obtain ⟨f, ⟨⟨s, z, ⟨es⟩, ⟨ez⟩⟩, ⟨t, w, ⟨et⟩, ⟨ew⟩⟩⟩, h₁, h₀, hc⟩ :=
    GridCondition.exists_relative_string (C := moritaGridCondition k) x
      (oneCell C) F hF
  have e {b b' : SimplexCategory} (g : b' ⟶ b) :
      ((moritaGrids k).map (X := (SegalGamma.mk 1, op ⦋1⦌, op ⦋0⦌, op b))
        (Y := (SegalGamma.mk 1, op ⦋1⦌, op ⦋0⦌, op b')) (𝟙 _, 𝟙 _, 𝟙 _, g.op)).toFunctor =
      GridCondition.restrictVertices (C := moritaGridCondition k) g.toOrderHom :=
    (moritaGridCondition k).map_lengths (SegalGamma.mk 1) (op ⦋1⦌) (op ⦋0⦌) g
  refine ⟨C, f, ⟨⟨s, z, ?_, ?_⟩, ⟨t, w, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨eqToIso (congrArg (fun F ↦ F.obj s) (e (SimplexCategory.δ (n := 1) 2))) ≪≫ es⟩
  · exact ⟨eqToIso (congrArg (fun F ↦ F.obj s) (e (SimplexCategory.δ (n := 1) 1))) ≪≫ ez ≪≫
      eqToIso (congrArg (fun F ↦ F.obj z) (e (SimplexCategory.σ (n := 0) 0))).symm⟩
  · exact ⟨eqToIso (congrArg (fun F ↦ F.obj t) (e (SimplexCategory.δ (n := 1) 0))) ≪≫ et⟩
  · exact ⟨eqToIso (congrArg (fun F ↦ F.obj t) (e (SimplexCategory.δ (n := 1) 1))) ≪≫ ew ≪≫
      eqToIso (congrArg (fun F ↦ F.obj w) (e (SimplexCategory.σ (n := 0) 0))).symm⟩
  · exact (congrArg (fun F ↦ F.obj f) (e (SimplexCategory.δ (n := 0) 1))).trans h₁
  · exact (congrArg (fun F ↦ F.obj f) (e (SimplexCategory.δ (n := 0) 0))).trans h₀
  · exact (hc (ColourMap.id 1) (SimplexCategory.δ (n := 0) 1).toOrderHom OrderHom.id
      (moritaGridCondition.ofPlane (objPlane X (Fin 1)) (isMorita_objPlane X _)) hl
      (oneCell_faces C).1 hFl).trans
        (GridCondition.restrS_constString (C := moritaGridCondition k) _ _).symm
  · exact (hc (ColourMap.id 1) (SimplexCategory.δ (n := 0) 0).toOrderHom OrderHom.id
      (moritaGridCondition.ofPlane (objPlane Y (Fin 1)) (isMorita_objPlane Y _)) hr
      (oneCell_faces C).2 hFr).trans
        (GridCondition.restrS_constString (C := moritaGridCondition k) _ _).symm

end moritaGridCondition

end BraidedDualizability.BrTensModel

end
