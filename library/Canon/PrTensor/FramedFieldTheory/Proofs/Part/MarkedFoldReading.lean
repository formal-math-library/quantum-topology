/-
The readings of a part of the marked part at one and two.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedReadingMap
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PairImages
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedFolds
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.Part

/-!
# The readings of a part of the marked part

A map to the marked part of a change of objects reads the homotopy categories on points of the
first direction in pointed objects, compatibly with Segal's category. So the readings at `⟨1⟩`
and `⟨2⟩` form a fold reading.

## Main definitions

* `BraidedDualizability.FramedPart.partReadingAt`: the readings.
* `BraidedDualizability.FramedPart.partFoldReading`: the fold reading.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open HigherCat.SegalDiagram
open CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.FramedPointing (line lineMap lineAct lineAct_comp_lineMap)

noncomputable section

namespace BraidedDualizability.FFT

variable {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})} {S S' S'' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {h' : IsMarked σ'} {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''} {h'' : IsMarked σ''}

/-- A composite of maps of marked spaces carries a base to the image of its image. -/
theorem markMapComp_obj_eq {F : MarkMap h h'} {G : MarkMap h' h''} {a : MarkedBicat h}
    {b : MarkedBicat h'} {c : MarkedBicat h''} (hF : F.obj a = b) (hG : G.obj b = c) :
    (markMapComp F G).obj a = c :=
  (congrArg G.obj hF).trans hG

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} (hA : IsSymmetricMonoidal A)
  [∀ m, SSet.KanComplex (Q.obj m)]
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (hD : IsSymmetricMonoidal D)
  (ι : D ⟶ markedPart (repointed A (pointingTarget τ))
    (markingsProj (readingMarks (τ := τ) fun m => (hA.1 m).1)))
  (hC : ∀ m, IsSegalSpace (markedLine (τ := τ) (fun m => (hA.1 m).1) m))

/-- The reading of a value of a part of the marked part. -/
def partReadingAt (m : SegalGamma) :
    HoPoint (isSegalSpace_firstSlice hD m) ⥤
      FFT.PointedObj (cellsBase (e := e) (fun m => (hA.1 m).1) m) :=
  HoPoint.map (hZ' := hC m) (lineMap ι m) ⋙ markedReading (fun m => (hA.1 m).1) m (hC m)

/-- The readings are natural in Segal's category. -/
theorem map_comp_partReadingAt {m m' : SegalGamma} (f : m ⟶ m') :
    HoPoint.map (hZ := isSegalSpace_firstSlice hD m) (hZ' := isSegalSpace_firstSlice hD m')
        (lineAct D f) ⋙ partReadingAt hA hD ι hC m' =
      partReadingAt hA hD ι hC m ⋙ FFT.mapPointed (cellsMarkMap f fun m => (hA.1 m).1)
        (cellsMarkMap_obj_cellsBase (fun m => (hA.1 m).1) f) := by
  unfold partReadingAt
  rw [← Functor.assoc, FFT.map_comp_map (lineAct_comp_lineMap ι f), Functor.assoc, Functor.assoc,
    map_comp_markedReading (fun m => (hA.1 m).1) f (hC m) (hC m')]

/-- **The readings at `⟨1⟩` and `⟨2⟩` form a fold reading.** -/
def partFoldReading {a₁ : MarkedBicat (cellsMarked (fun m => (hA.1 m).1) (1 : ℕ))}
    (ha : (FFT.markMapId (cellsMarked (fun m => (hA.1 m).1) (1 : ℕ))).obj
      (cellsBase (e := e) (fun m => (hA.1 m).1) (1 : ℕ)) = a₁) :
    FFT.FoldReading (P := hoPointsDiagram hD)
      (cellsBase (e := e) (fun m => (hA.1 m).1) (2 : ℕ))
      (partReadingAt hA hD ι hC (1 : ℕ) ⋙
        FFT.mapPointed (FFT.markMapId (cellsMarked (fun m => (hA.1 m).1) (1 : ℕ))) ha) where
  two := partReadingAt hA hD ι hC (2 : ℕ)
  markMap χ := FFT.markMapComp (cellsMarkMap χ fun m => (hA.1 m).1)
    (FFT.markMapId (cellsMarked (fun m => (hA.1 m).1) (1 : ℕ)))
  obj_base χ := FFT.markMapComp_obj_eq (cellsMarkMap_obj_cellsBase (fun m => (hA.1 m).1) χ) ha
  iso χ := eqToIso (((congrArg (partReadingAt hA hD ι hC (2 : ℕ) ⋙ ·)
    (FFT.mapPointed_comp _ _ (cellsMarkMap_obj_cellsBase (fun m => (hA.1 m).1) χ) ha _)).trans
      (Functor.assoc _ _ _).symm).trans
    ((congrArg (· ⋙ FFT.mapPointed (FFT.markMapId (cellsMarked (fun m => (hA.1 m).1) (1 : ℕ))) ha)
      (map_comp_partReadingAt hA hD ι hC χ).symm).trans (Functor.assoc _ _ _)))
  pair b c := by
    exact isEquivalence_segalPair hA b c

end BraidedDualizability.FramedPart

end
