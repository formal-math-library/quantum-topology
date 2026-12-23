/-
The reading of a part of the marked space.
-/
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedFoldReading
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedLabels
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ObjectPaths
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointReadingFaithful
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedFunctors
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.ObjectReading
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.WitnessLaws

/-!
# The reading of a part of the marked space

A map to the marked space reads the homotopy category on points of the first direction at `⟨1⟩`
in pointed objects based at the label of the vector spaces. An object is pointed by a point of
the sub-4-category in the component of the vertex of the object, and along inclusions of
components the reading is faithful.

* `BraidedDualizability.RigidField.partReading`: the reading.
* `BraidedDualizability.RigidField.partReading_obj`, `π₀_mk_partLabel`, `isPoint_partReading`:
  the objects.
* `BraidedDualizability.RigidField.faithful_partReading`: faithfulness.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open BraidedDualizability.FramedPointing (line lineMap)

namespace BraidedDualizability.FramedPart

/-- The functor of the first directions of a levelwise inclusion of components is faithful. -/
theorem faithful_map_lineMap {n : ℕ} {C B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (ι : C ⟶ B) (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K)) {m : SegalGamma}
    {hZ : IsSegalSpace (line C m)} {hZ' : IsSegalSpace (line B m)} :
    (HoPoint.map (hZ := hZ) (hZ' := hZ') (lineMap ι m)).Faithful :=
  faithful_map_of_componentInclusion fun _ => hι m _

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} (hA : IsSymmetricMonoidal A)
  [∀ m, SSet.KanComplex (Q.obj m)]
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (hD : IsSymmetricMonoidal D)
  (ι : D ⟶ markedPart (repointed A (pointingTarget τ))
    (markingsProj (readingMarks (τ := τ) fun m => (hA.1 m).1)))
  (hC : ∀ m, IsSegalSpace (markedLine (τ := τ) (fun m => (hA.1 m).1) m))

/-- Along inclusions of components, over complete rows of 1-cells, a based reading of a part is
faithful. -/
theorem faithful_partReadingAt_mapPointed
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K)) {m : SegalGamma}
    (hcomp : ∀ b, IsCompleteSegalSpace (((A.obj m).cells 1).obj b))
    {a : MarkedBicat (cellsMarked (fun m => (hA.1 m).1) m)}
    (ha : (FFT.markMapId (cellsMarked (fun m => (hA.1 m).1) m)).obj
      (cellsBase (e := e) (fun m => (hA.1 m).1) m) = a) :
    (partReadingAt hA hD ι hC m ⋙ FFT.mapPointed (FFT.markMapId _) ha).Faithful := by
  have := faithful_map_lineMap ι hι (hZ := isSegalSpace_firstSlice hD m) (hZ' := hC m)
  have := faithful_pointReading (τ := τ) (hA := fun m => (hA.1 m).1)
    (isSegalSpace_readingRow (fun m => (hA.1 m).1) m (hC m)) hcomp
  have := faithful_markedReading (τ := τ) (hA := fun m => (hA.1 m).1) (hC := hC m)
  have := FFT.faithful_mapPointed (FFT.markMapId (cellsMarked (fun m => (hA.1 m).1) m)) ha
    fun f g => ⟨fun α β h => (FFT.cell_markMapId α).symm.trans
      (h.trans (FFT.cell_markMapId β)), fun α => ⟨α, FFT.cell_markMapId α⟩⟩
  unfold partReadingAt
  infer_instance

end BraidedDualizability.FramedPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} (hA : IsSymmetricMonoidal A)

/-- The first directions of the marked space are Segal spaces. -/
theorem isSegalSpace_markedLine (m : SegalGamma) :
    IsSegalSpace (markedLine (τ := pointSpaceι P hP R) (fun m => (hA.1 m).1) m) :=
  isSegalSpace_firstSlice (isSymmetricMonoidal_markedSpace hA (isPointAt_of_segal hP)) m

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (ι : D ⟶ markedSpace P hP R hA)
  (hD : IsSymmetricMonoidal D)

include hP in
/-- The base of the reading. -/
theorem partBase_eq :
    (FFT.markMapId (cellsMarked (fun m => (hA.1 m).1) ((1 : ℕ) : SegalGamma))).obj
        (cellsBase (e := e) (fun m => (hA.1 m).1) ((1 : ℕ) : SegalGamma)) =
      labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) :=
  congrArg MarkedBicat.mk (baseVertex_one P hP)

/-- **The reading of a diagram over the marked space.** -/
def partReading : gammaLevel (hoPointsDiagram hD) 1 ⥤
    FFT.PointedObj (labelObj P (markedComparison P.complete)
      (vectObj P (markedComparison P.complete))) :=
  haveI := kanComplex_pointSpace P hP R hA
  partReadingAt hA hD ι (isSegalSpace_markedLine hA) ((1 : ℕ) : SegalGamma) ⋙
    FFT.mapPointed (FFT.markMapId _) (partBase_eq (hP := hP) hA)

/-- The new object at which an object is pointed. -/
def partLabel (b : gammaLevel (hoPointsDiagram hD) 1) :
    ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌ :=
  haveI := kanComplex_pointSpace P hP R hA
  markedLabel ((HoPoint.map (hZ' := isSegalSpace_markedLine hA ((1 : ℕ) : SegalGamma))
    (lineMap ι ((1 : ℕ) : SegalGamma))).obj b)

/-- **An object is pointed at its new object.** -/
theorem partReading_obj (b : gammaLevel (hoPointsDiagram hD) 1) :
    (partReading hA ι hD).obj b =
      ⟨⟨pointEnd (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) (partLabel hA ι hD b))⟩,
        unitArr P hP (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) (partLabel hA ι hD b))⟩ := by
  have := kanComplex_pointSpace P hP R hA
  exact FFT.PointedObj.eq_of_edge
    ((FFT.edge_obj_mapPointed_id (partBase_eq (hP := hP) hA) _).trans (point_obj_markedReading _))

/-- The new object is in the component of the vertex of the object. -/
theorem π₀_mk_partLabel (b : gammaLevel (hoPointsDiagram hD) 1) :
    SSet.π₀.mk (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) (partLabel hA ι hD b)) =
      SSet.π₀.mk (objectVertex (ι ≫ markedSpaceι P hP R hA) b.point) := by
  have := kanComplex_pointSpace P hP R hA
  exact π₀_mk_app_eq _ ((π₀_mk_markedLabel _).trans (congrArg SSet.π₀.mk
    (objectNew_markedPartι (A := A) (pointingTarget (pointSpaceι P hP R))
      (markingsProj (readingMarks fun m => (hA.1 m).1)) ι (m := 1)
      (hC := isSegalSpace_markedLine hA ((1 : ℕ) : SegalGamma)) b).symm))

/-- **The points are points of the sub-4-category.** -/
theorem isPoint_partReading (b : gammaLevel (hoPointsDiagram hD) 1) :
    IsPoint P (markedComparison P.complete) R ((partReading hA ι hD).obj b).point := by
  rw [partReading_obj]
  exact isPoint_markPoint (partLabel hA ι hD b)

/-- **Along inclusions of components the reading is faithful.** -/
theorem faithful_partReading (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K)) :
    (partReading hA ι hD).Faithful := by
  have := kanComplex_pointSpace P hP R hA
  exact faithful_partReadingAt_mapPointed hA hD ι (isSegalSpace_markedLine hA) hι
    (fun b => CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega)
      (P.complete.2.2 _) b) (partBase_eq (hP := hP) hA)

end BraidedDualizability.RigidField

end
