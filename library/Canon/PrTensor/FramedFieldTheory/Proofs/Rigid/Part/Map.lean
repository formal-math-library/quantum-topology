/-
Values of the part on classes of valid and good cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.ValidGoodPart
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.PartMap

/-!
# The map of the part of rigid cells

The part on a class `V` of 1-cells over valid ones and a class `G` of 2-cells over good ones
maps to the presented space with values below dimension three equivalent to labels of the
sub-4-category.

* `BraidedDualizability.RigidField.isBrTensPartMap_of_cellClasses`: the values.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)

namespace BraidedDualizability.RigidField

open Reading FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}

/-- **Values of the part on two classes of cells.** -/
theorem isBrTensPartMap_of_cellClasses (hC : Closed P (markedComparison P.complete) R)
    {C D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (ψ : C ⟶ pointed P hP R) (ι : D ⟶ C)
    {V : Set (((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)}
    {G : Set (((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)}
    (hι : ∀ K, Set.range (((ι.app (1 : ℕ)).app K).app (op ⦋0⦌)) ⊆
      cellPart cellShapes (cellClasses C V G) (1 : ℕ) K)
    (hV : ∀ w ∈ V, IsValidCell P hP R (((ψ.app (1 : ℕ)).app (op arrShape)).app (op ⦋0⦌) w))
    (hG : ∀ w ∈ G, IsGoodCell P hP R (((ψ.app (1 : ℕ)).app (op squareShape)).app (op ⦋0⦌) w))
    (h₃ : ∀ b : ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj
        (D.obj (1 : ℕ))).Obj,
      ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
        (M N : (⊤ : SubBrTens k).Two C C') (f : (⊤ : SubBrTens k).Three M N), R.three f.1 ∧
        IsEquivalentObj _ (objMap ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).map
            (((ι ≫ ψ) ≫
                repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ))) b) (objMap
          (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _) (P.three f))) :
    FFT.IsBrTensPartMap P R ((ι ≫ ψ) ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)) := by
  refine isBrTensPartMap_of_cellPart hC ψ ι hι arrShape_mem_cellShapes squareShape_mem_cellShapes
    (fun w hw => hV w ?_) (fun w hw => hG w ?_) h₃
  · have h := mem_cellClasses_arrShape.1 hw (𝟙 _)
    rwa [C.map_id] at h
  · have h := mem_cellClasses_squareShape.1 hw (𝟙 _)
    rwa [C.map_id] at h

end BraidedDualizability.RigidField

end
