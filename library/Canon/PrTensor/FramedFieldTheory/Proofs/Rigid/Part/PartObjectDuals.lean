/-
Exact pairings of the objects of the rigid part.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.DualObjects
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Object
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PartLines
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PartReading
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PointProducts
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.ReadingClasses

/-!
# Duals of the objects of the rigid part

The part of the marked space on valid 1-cells and good 2-cells reads the homotopy category on
points of its first direction fully and faithfully in the valid pointed 1-morphisms, frames every
object of `RigidBrTens` and maps to the classes of what it reads. So each of its objects is in an
exact pairing.

* `BraidedDualizability.RigidField.spaceReading`: the reading of the marked space at `⟨1⟩`.
* `BraidedDualizability.RigidField.ReadsValid`: valid 1-cells are exactly those read as valid.
* `BraidedDualizability.RigidField.exists_exactPairing_markedPart`: the pairings.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open HigherCat.HoPoint (arrow)
open BraidedDualizability.FramedPointing (line lineMap hoPointsMap)
open scoped Bicategory

namespace BraidedDualizability.FFT

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ HigherCat.Bridge.discreteSpace S} {h : IsMarked σ} {b a : MarkedBicat h}
  (hb : (markMapId h).obj b = a)

/-- The identity along an equality of bases is full. -/
theorem full_mapPointed_id : (mapPointed (markMapId h) hb).Full := by
  obtain rfl : b = a := hb
  exact (congrArg (fun T : PointedObj b ⥤ PointedObj b => T.Full) (mapPointed_id rfl)).mpr
    inferInstance

end BraidedDualizability.FFT

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (hD : IsSymmetricMonoidal D)
  {ι : D ⟶ markedSpace P hP R hA}

variable (P hP R hA) in
/-- The first direction of the marked space at `⟨1⟩` is a Segal space. -/
theorem isSegalSpace_spaceLine : IsSegalSpace (line (markedSpace P hP R hA) (1 : ℕ)) :=
  isSegalSpace_markedLine hA _

variable (P hP R hA) in
/-- The reading of the marked space at `⟨1⟩`, based at the label of the vector spaces. -/
def spaceReading : HoPoint (isSegalSpace_spaceLine P hP R hA) ⥤
    FFT.PointedObj (labelObj P (markedComparison P.complete)
      (vectObj P (markedComparison P.complete))) :=
  haveI := kanComplex_pointSpace P hP R hA
  markedReading (fun m => (hA.1 m).1) ((1 : ℕ) : SegalGamma) (isSegalSpace_markedLine hA _) ⋙
    FFT.mapPointed (FFT.markMapId _) (partBase_eq (hP := hP) hA)

/-- The part has every object of the pointed space. -/
theorem exists_objMap_eq_of_units
    (hU : CellUnits (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA))
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
      ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
        z ∈ cellPart cellShapes
          (cellClasses (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA)) m K)
    (y : ((pointed P hP R).obj (1 : ℕ)).Obj) :
    ∃ a : (D.obj (1 : ℕ)).Obj, objMap ((ι ≫ markedSpaceι P hP R hA).app (1 : ℕ)) a = y := by
  obtain ⟨z, rfl⟩ := exists_markedSpace_object hA y
  obtain ⟨a, rfl⟩ := ((hι _ _).2 z).2 (hU.mem_cellPart_zeroIndex z)
  exact ⟨a, rfl⟩

/-- Every object of the sub-4-category frames an object read. -/
theorem exists_frame_partReading
    (h : ∀ y : ((pointed P hP R).obj (1 : ℕ)).Obj,
      ∃ a : (D.obj (1 : ℕ)).Obj, objMap ((ι ≫ markedSpaceι P hP R hA).app (1 : ℕ)) a = y)
    (X : R.Obj) :
    ∃ (x : gammaLevel (hoPointsDiagram hD) 1)
      (f : PointFrame P (markedComparison P.complete) R ((partReading hA ι hD).obj x).point),
      f.obj = ⟨⟨X.1, trivial⟩⟩ := by
  obtain ⟨b, ⟨o, ho, v, hv⟩, rfl⟩ :=
    exists_objectFrame_of_objMap _ h (isPointAt_of_segal hP) X
  obtain ⟨v', ⟨hv'⟩⟩ := exists_frame_of_π₀_eq (π₀_mk_partLabel hA ι hD ⟨b⟩).symm v hv
  have key : ∀ p, p = (⟨⟨_⟩, unitArr P hP (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌)
      (partLabel hA ι hD ⟨b⟩))⟩ : FFT.PointedObj (labelObj P
        (markedComparison P.complete) (vectObj P (markedComparison P.complete)))) →
      ∃ f : PointFrame P (markedComparison P.complete) R p.point, f.obj = ⟨⟨X.1, trivial⟩⟩ := by
    rintro _ rfl
    exact ⟨⟨labelIndex P X, ho, v', hv'⟩, rfl⟩
  exact ⟨⟨b⟩, key _ (partReading_obj hA ι hD ⟨b⟩)⟩

/-- The point read at the unit is invertible. -/
theorem isInvertible_partReading_unit :
    letI := (segalDiagram_hoPointsDiagram hD).monoidalCategory
    IsInvertible (a := labelObj P (markedComparison P.complete)
        (vectObj P (markedComparison P.complete)))
        ((partReading hA ι hD).obj (𝟙_ (gammaLevel (hoPointsDiagram hD) 1))).point := by
  let := (segalDiagram_hoPointsDiagram hD).monoidalCategory
  obtain ⟨w, hw, ⟨i⟩⟩ := exists_invertible_comp_unitArr P hP
    (π₀_mk_partLabel hA ι hD (segalDiagram_hoPointsDiagram hD).unitObj)
  have key : ∀ p, p = (⟨⟨_⟩, unitArr P hP (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌)
      (partLabel hA ι hD (segalDiagram_hoPointsDiagram hD).unitObj))⟩ : FFT.PointedObj (labelObj P
        (markedComparison P.complete) (vectObj P (markedComparison P.complete)))) → IsInvertible
      (a := labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)))
      p.point := by
    rintro _ rfl
    exact ((isInvertible_unitArr_unit _ hD).comp hw).of_iso i
  exact key _ (partReading_obj hA ι hD _)

variable (P hP R hA) in
/-- The marked space is read in valid pointings exactly along valid 1-cells. -/
def ReadsValid : Prop :=
  ∀ (b b' : HoPoint (isSegalSpace_spaceLine P hP R hA))
      (f : b ⟶ b') (w : ((line (markedSpace P hP R hA) (1 : ℕ)) _⦋1⦌) _⦋0⦌),
      SSet.π₀.mk w = (arrow f).edgeClass →
      ∀ {m : MarkedArr (isMarked_levelCells P.complete.1.1)
          ((spaceReading P hP R hA).obj b).obj ((spaceReading P hP R hA).obj b').obj}
        (π : FFT.Pointing ((spaceReading P hP R hA).obj b).point
          ((spaceReading P hP R hA).obj b').point m),
        (spaceReading P hP R hA).map f = FFT.PointedObj.homMk m π →
        (lineArrow w ∈ validMarked P hP R hA ↔
          IsValid P (markedComparison P.complete) R (q := ((spaceReading P hP R hA).obj b').point)
            (t := compArr ((spaceReading P hP R hA).obj b).point m) π)

section Readings

variable (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
      ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
        z ∈ cellPart cellShapes
          (cellClasses (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA)) m K)
  (L : CellLaws (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA))
  (hU : CellUnits (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA))
  (hV : ReadsValid P hP R hA) {hD₁ : IsSegalSpace (line D (1 : ℕ))}
  {Φ : HoPoint hD₁ ⥤ FFT.PointedObj
    (labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)))}
  (hΦ : Φ = HoPoint.map (lineMap ι (1 : ℕ)) ⋙ spaceReading P hP R hA)
  {x y : HoPoint hD₁}

/-- The reading of the part is that of the marked space. -/
theorem partReading_eq : partReading hA ι hD =
    HoPoint.map (hZ := isSegalSpace_firstSlice hD _) (lineMap ι (1 : ℕ)) ⋙
      spaceReading P hP R hA := by
  unfold partReading spaceReading partReadingAt
  rfl

include hι L hU hV hΦ

/-- The reading is full on valid pointings. -/
theorem exists_map_partReading_eq
    {m : MarkedArr (isMarked_levelCells P.complete.1.1) (Φ.obj x).obj (Φ.obj y).obj}
    (π : FFT.Pointing (Φ.obj x).point (Φ.obj y).point m)
    (hπ : IsValid P (markedComparison P.complete) R (q := (Φ.obj y).point)
      (t := compArr (Φ.obj x).point m) π) :
    ∃ f : x ⟶ y, Φ.map f = FFT.PointedObj.homMk m π := by
  subst hΦ
  have := kanComplex_pointSpace P hP R hA
  have := full_markedReading (τ := pointSpaceι P hP R) (hA := fun m => (hA.1 m).1)
    (m := ((1 : ℕ) : SegalGamma)) (hC := isSegalSpace_markedLine hA _)
  have := FFT.full_mapPointed_id
    (h := cellsMarked (fun m => (hA.1 m).1) ((1 : ℕ) : SegalGamma)) (partBase_eq (hP := hP) hA)
  have : (spaceReading P hP R hA).Full := by
    unfold spaceReading
    infer_instance
  obtain ⟨c, hc⟩ := (spaceReading P hP R hA).map_surjective
    (X := (HoPoint.map (lineMap ι (1 : ℕ))).obj x) (Y := (HoPoint.map (lineMap ι (1 : ℕ))).obj y)
    (FFT.PointedObj.homMk m π)
  obtain ⟨w, hw⟩ := SSet.π₀.mk_surjective (arrow c).edgeClass
  have hv := (hV _ _ c w hw π hc).2 hπ
  obtain ⟨g, hg⟩ := exists_lineMap_map_eq hι L hU c hw hv
  exact ⟨g, (congrArg (spaceReading P hP R hA).map hg).trans hc⟩

/-- What it reads is valid. -/
theorem isValid_map_partReading (f : x ⟶ y)
    {m : MarkedArr (isMarked_levelCells P.complete.1.1) (Φ.obj x).obj (Φ.obj y).obj}
    (π : FFT.Pointing (Φ.obj x).point (Φ.obj y).point m)
    (hf : Φ.map f = FFT.PointedObj.homMk m π) :
    IsValid P (markedComparison P.complete) R (q := (Φ.obj y).point)
      (t := compArr (Φ.obj x).point m) π := by
  subst hΦ
  obtain ⟨w, hw⟩ := SSet.π₀.mk_surjective (arrow ((HoPoint.map
    (hZ' := isSegalSpace_spaceLine P hP R hA) (lineMap ι (1 : ℕ))).map f)).edgeClass
  have hv := lineArrow_mem_validMarked hι L hU f hw
  exact (hV _ _ _ w hw π hf).1 hv

end Readings

/-- **Exact pairings of the objects of the part.** -/
theorem exists_exactPairing_markedPart (hR : R.IsRigidBrTens)
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
      ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
        z ∈ cellPart cellShapes
          (cellClasses (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA)) m K)
    (L : CellLaws (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA))
    (hU : CellUnits (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA))
    (hV : ReadsValid P hP R hA) :
    letI := (segalDiagram_hoPointsDiagram hD).monoidalCategory
    ∀ x : gammaLevel (hoPointsDiagram hD) 1, ∃ y, Nonempty (ExactPairing x y) := by
  have := kanComplex_pointSpace P hP R hA
  have := faithful_partReading hA ι hD fun m K => (hι m K).1
  obtain ⟨Xv, hXv, path, hmap⟩ := exists_path_partReading hA hD ι
  exact exists_exactPairing_of_reading hD
    ((ι ≫ markedSpaceι P hP R hA) ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R))
    (Φ := partReading hA ι hD) hR
    (partFoldReading hA hD ι (isSegalSpace_markedLine hA) (partBase_eq (hP := hP) hA))
    (isPoint_partReading hA ι hD) (exists_map_partReading_eq hι L hU hV (partReading_eq hD))
    (isValid_map_partReading hι L hU hV (partReading_eq hD))
    (isInvertible_partReading_unit hD)
    (exists_frame_partReading hD (exists_objMap_eq_of_units hU hι))
    Xv hXv path hmap

end BraidedDualizability.RigidField

end
