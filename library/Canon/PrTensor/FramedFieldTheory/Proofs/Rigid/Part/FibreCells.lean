/-
The good 2-cells of the points over pins.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.FibreWitness
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.MarkedInvariance
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PinFibrePart
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.WitnessCells

/-!
# Good 2-cells of the points over pins

A 2-cell of the points over pins has in the component of its marked cell a marked cell exactly
over the cell of its pin, whose pointings are those of the marked rows of the faces. So its marked
cell is good exactly when its 2-morphism is good for these pointings.

* `BraidedDualizability.RigidField.mem_cellsPreimage_goodMarked_iff`: the criterion.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismProgram.Noncompact

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

/-- The marks at the vertices of the edge of a 1-morphism. -/
theorem markAt_edge {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {hW : IsMarked σ} {a b : MarkedBicat hW} (f : a ⟶ b) :
    markAt σ f.edge (0 : Fin 2) = a.mark ∧ markAt σ f.edge (1 : Fin 2) = b.mark :=
  ⟨(congrArg (fun χ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => markOf σ (levelMap χ f.edge))
      (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) =
        SimplexCategory.δ (1 : Fin 2))).trans f.start_eq,
    (congrArg (fun χ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => markOf σ (levelMap χ f.edge))
      (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) =
        SimplexCategory.δ (0 : Fin 2))).trans f.end_eq⟩

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} (hA : IsSymmetricMonoidal A)
  (θ : labelledPins (endMark P hP R) ⟶
    ((repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).obj (1 : ℕ)).cells 1)

/-- The labels of the pin of a 2-cell are the marks of its side. -/
theorem labelsOf_pinFibrePin (c : (((pinFibre hA θ) _⦋1⦌) _⦋1⦌) _⦋0⦌) (v : Fin 2) :
    labelsOf ((((pinFibrePin hA θ).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c) v =
      markAt (pinFibreMark hA θ) (edgeSource ((pinFibre hA θ) _⦋1⦌) c) v := by
  refine Eq.trans ?_ (markAt_pinFibre hA θ _ v).symm
  have e := congrArg (fun t => t.app (op ⦋0⦌) c)
    (((pinFibrePin hA θ).app (op ⦋1⦌)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
  exact congrFun ((congrArg labelsOf e).trans
    (labelsOf_map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op _)).symm v

variable {hA θ}
  (hpin : ∀ (a b : ℕ) (y : (((labelledPins (endMark P hP R)) _⦋a⦌) _⦋b⦌) _⦋0⦌),
    repointedPin ((((θ.app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) y :
      (((repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).obj (1 : ℕ)).obj
        (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌)) =
      (((labelsToMarks (endMark P hP R)).app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) y)
  (hobj : ∀ (a b : ℕ) (y : (((labelledPins (endMark P hP R)) _⦋a⦌) _⦋b⦌) _⦋0⦌) (v : Fin (a + 1)),
    repointedObject ((((θ.app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) y :
      (((repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).obj (1 : ℕ)).obj
        (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌)) v = labelsOf y v)

/-- A 2-cell at the indices of the square is one of square shape. -/
abbrev squareShapeCell {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    (z : ((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋1⦌))) _⦋0⦌) :
    ((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌ := z

/-- A class made of components contains a 2-cell exactly when it contains one in its component. -/
theorem mem_squareCells_iff_of_π₀ {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {V : Set (((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)}
    (hV : ∀ z z', SSet.π₀.mk z = SSet.π₀.mk z' → z ∈ V → z' ∈ V)
    {z w : ((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋1⦌))) _⦋0⦌}
    (h : SSet.π₀.mk w = SSet.π₀.mk z) : z ∈ squareCells V ↔ squareShapeCell w ∈ V :=
  ⟨hV z w h.symm, hV w z h⟩

/-- A 2-cell has a good marked cell exactly when a marked cell in the same component is good. -/
theorem mem_cellsPreimage_iff_of_π₀ (c : (((pinFibre hA θ) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    {w : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋1⦌))) _⦋0⦌}
    (h : SSet.π₀.mk w = SSet.π₀.mk (pinFibrePart hA θ c)) :
    c ∈ cellsPreimage (pinFibreSnd hA θ) (goodMarked P hP R hA) ↔
      squareShapeCell (C := markedSpace P hP R hA) w ∈ goodMarked P hP R hA := by
  have e : pinFibrePart hA θ c ∈ goodEnds (P := P) (hP := hP) (R := R) (hA := hA) ↔
      squareShapeCell (C := markedSpace P hP R hA) w ∈ goodMarked P hP R hA :=
    mem_squareCells_iff_of_π₀ (C := markedSpace P hP R hA) goodMarked_congr h
  exact e

/-- **A 2-cell over pins has a good marked cell exactly when its 2-morphism is good for the
pointings of its sides.** -/
theorem mem_cellsPreimage_goodMarked_iff {hW : IsMarked (pinFibreMark hA θ)}
    {a b : MarkedBicat hW} {s t : a ⟶ b} (μ : s ⟶ t)
    (c : (((pinFibre hA θ) _⦋1⦌) _⦋1⦌) _⦋0⦌) (hμ : HoPoint.arrow μ = HoArrow.ofEdge c) :
    c ∈ cellsPreimage (pinFibreSnd hA θ) (goodMarked P hP R hA) ↔
      IsGood P (markedComparison P.complete) R
        ((isWitnessMarking_fibre hA θ (fun a => hpin a 0) (fun a => hobj a 0)).pointing
          (hΦ := markOf_fibrePinned hA θ) s)
        ((isWitnessMarking_fibre hA θ (fun a => hpin a 0) (fun a => hobj a 0)).pointing
          (hΦ := markOf_fibrePinned hA θ) t)
        (markPoint a.mark ◁
          (witnessMap hW (fibrePinned hA θ) (markOf_fibrePinned hA θ)).pseudofunctor.map₂ μ) := by
  obtain ⟨w, hu, hπ, hv⟩ := exists_underCell_fibre hA θ c
  have hs : s.edge = edgeSource ((pinFibre hA θ) _⦋1⦌) c := congrArg HoArrow.src hμ
  have ht : t.edge = edgeTarget ((pinFibre hA θ) _⦋1⦌) c := congrArg HoArrow.tgt hμ
  have H := isWitnessMarking_fibre hA θ (fun a => hpin a 0) (fun a => hobj a 0)
  have h1 := H.mem_goodMarked_iff (hΦ := markOf_fibrePinned hA θ) μ hμ
  have h2 := h1 (squareShapeCell (C := markedSpace P hP R hA) w)
  refine Iff.trans (mem_cellsPreimage_iff_of_π₀ c hπ)
    (h2 ?_ ?_ ?_ ((hv 0).trans ?_) ((hv 1).trans ?_))
  · exact ((congrArg (fun z => repointedObject z (0 : Fin 2)) hu).trans (hobj 1 1 _ 0)).trans
      ((labelsOf_pinFibrePin hA θ c 0).trans
        ((congrArg (fun z => CobordismLow.DimensionTwo.DualPart.markAt _ z (0 : Fin 2))
          hs.symm).trans (markAt_edge s).1))
  · exact ((congrArg (fun z => repointedObject z (1 : Fin 2)) hu).trans (hobj 1 1 _ 1)).trans
      ((labelsOf_pinFibrePin hA θ c 1).trans
        ((congrArg (fun z => CobordismLow.DimensionTwo.DualPart.markAt _ z (1 : Fin 2))
          hs.symm).trans (markAt_edge s).2))
  · exact (congrArg repointedPin hu).trans (hpin 1 1 _)
  · exact congrArg (fun z => HoPoint.arrow
      ((witnessChainMarking (fibreRow hA θ) z).pointing 0 1 (Fin.zero_le _))) hs.symm
  · exact congrArg (fun z => HoPoint.arrow
      ((witnessChainMarking (fibreRow hA θ) z).pointing 0 1 (Fin.zero_le _))) ht.symm

end BraidedDualizability.RigidField

end
