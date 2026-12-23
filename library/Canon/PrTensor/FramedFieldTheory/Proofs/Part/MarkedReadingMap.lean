/-
The reading of the marked part is natural in Segal's category.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedReading
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointReadingMap

/-!
# Naturality of the reading of the marked part

A map of Segal's category gives maps of the first directions of the marked part, of the rows of
markings and of the fixed rows. So the reading of the image is the image of the reading.

## Main results

* `BraidedDualizability.FFT.comp_inverseOfBijective`: inverses of natural bijective functors are
  natural.
* `BraidedDualizability.FramedPart.markedLineHom`: the maps of first directions.
* `BraidedDualizability.FramedPart.map_comp_markedReading`: the naturality of the reading.
-/

universe u v w v' w'

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

section Inverse

variable {C C' : Type w} [Category.{v} C] [Category.{v} C'] {D D' : Type w'} [Category.{v'} D]
  [Category.{v'} D'] {F : C ⥤ D} {F' : C' ⥤ D'} {G : C ⥤ C'} {G₀ : D ⥤ D'}
  (h₀ : Function.Bijective F.obj)
  (h₁ : ∀ p q : C, Function.Bijective fun c : p ⟶ q => F.map c)
  (h₀' : Function.Bijective F'.obj)
  (h₁' : ∀ p q : C', Function.Bijective fun c : p ⟶ q => F'.map c)

/-- The inverses of bijective functors commuting with two functors commute with them. -/
theorem comp_inverseOfBijective (h : G ⋙ F' = F ⋙ G₀) :
    G₀ ⋙ inverseOfBijective F' h₀' h₁' = inverseOfBijective F h₀ h₁ ⋙ G := by
  have key : (G₀ ⋙ inverseOfBijective F' h₀' h₁') ⋙ F' =
      (inverseOfBijective F h₀ h₁ ⋙ G) ⋙ F' := by
    rw [Functor.assoc, inverseOfBijective_comp, Functor.assoc, h, ← Functor.assoc,
      inverseOfBijective_comp, Functor.comp_id, Functor.id_comp]
  refine CategoryTheory.Functor.ext (fun x => h₀'.1 (Functor.congr_obj key x))
    fun x y f => (h₁' _ _).1 ?_
  have e := Functor.congr_hom key f
  simpa only [Functor.comp_map, F'.map_comp, eqToHom_map] using e

end Inverse

/-- Three squares of functors paste. -/
theorem comp_square₃ {X X' : Type*} [Category X] [Category X'] {Y Y' : Type*} [Category Y]
    [Category Y'] {Z Z' : Type*} [Category Z] [Category Z'] {T T' : Type*} [Category T]
    [Category T'] {a : X ⥤ X'} {b : Y ⥤ Y'} {c : Z ⥤ Z'} {d : T ⥤ T'} {r : X ⥤ Y} {r' : X' ⥤ Y'}
    {s : Y ⥤ Z} {s' : Y' ⥤ Z'} {p : Z ⥤ T} {p' : Z' ⥤ T'} (h : a ⋙ r' = r ⋙ b)
    (h' : b ⋙ s' = s ⋙ c) (h'' : c ⋙ p' = p ⋙ d) :
    a ⋙ r' ⋙ s' ⋙ p' = (r ⋙ s ⋙ p) ⋙ d := by
  rw [← Functor.assoc, h, Functor.assoc, ← Functor.assoc b, h', Functor.assoc, h'',
    ← Functor.assoc s, Functor.assoc r]

/-- The functor of a square of maps is a square of functors. -/
theorem map_comp_map {Z₁ Z₂ Z₁' Z₂' : SimplicialObject SSet.{u}} {hZ₁ : IsSegalSpace Z₁}
    {hZ₂ : IsSegalSpace Z₂} {hZ₁' : IsSegalSpace Z₁'} {hZ₂' : IsSegalSpace Z₂'} {φ : Z₁ ⟶ Z₂}
    {ψ : Z₂ ⟶ Z₂'} {φ' : Z₁ ⟶ Z₁'} {ψ' : Z₁' ⟶ Z₂'} (h : φ ≫ ψ = φ' ≫ ψ') :
    HoPoint.map (hZ := hZ₁) (hZ' := hZ₂) φ ⋙ HoPoint.map (hZ' := hZ₂') ψ =
      HoPoint.map (hZ := hZ₁) (hZ' := hZ₁') φ' ⋙ HoPoint.map ψ' := by
  rw [← HoPoint.map_comp, ← HoPoint.map_comp, h]

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} (hA : ∀ m, IsNUpleSegal (A.obj m))
  {m m' : SegalGamma} [SSet.KanComplex (Q.obj m)] [SSet.KanComplex (Q.obj m')] (f : m ⟶ m')
  (hC : IsSegalSpace (markedLine (τ := τ) hA m))
  (hC' : IsSegalSpace (markedLine (τ := τ) hA m'))

/-- The map of first directions of the marked part. -/
abbrev markedLineHom : markedLine (τ := τ) hA m ⟶ markedLine (τ := τ) hA m' :=
  Functor.whiskerLeft (sliceFunctor 0 (zeroIndex (n + 2))).op
    ((markedPart (repointed A (pointingTarget τ)) (markingsProj (readingMarks hA))).map f)

/-- The functors to the rows of markings are natural. -/
theorem map_comp_rowFunctor :
    HoPoint.map (hZ := hC) (hZ' := hC') (markedLineHom hA f) ⋙ rowFunctor hA m' hC' =
      rowFunctor hA m hC ⋙
        HoPoint.map (markRowHom (markings (readingMarks (τ := τ) hA)) f) :=
  FFT.map_comp_map (markRowMap_naturality (repointed A (pointingTarget τ))
    (markingsProj (readingMarks hA)) f)

/-- The functors to the fixed rows are natural. -/
theorem map_comp_toFixedRow :
    HoPoint.map (markRowHom (markings (readingMarks (τ := τ) hA)) f) ⋙ toFixedRow hA m' hC' =
      toFixedRow hA m hC ⋙ HoPoint.map (fixedRowHom hA f) :=
  FFT.comp_inverseOfBijective _ _ _ _ (FFT.map_comp_map (fixedRowHom_ι hA f))

/-- **The reading of the marked part is natural in Segal's category.** -/
theorem map_comp_markedReading :
    HoPoint.map (hZ := hC) (hZ' := hC') (markedLineHom hA f) ⋙ markedReading hA m' hC' =
      markedReading hA m hC ⋙
        FFT.mapPointed (cellsMarkMap f hA) (cellsMarkMap_obj_cellsBase hA f) :=
  FFT.comp_square₃ (map_comp_rowFunctor hA f hC hC') (map_comp_toFixedRow hA f hC hC')
    (map_comp_pointReading hA f (isSegalSpace_readingRow hA m hC)
      (isSegalSpace_readingRow hA m' hC'))

end BraidedDualizability.FramedPart

end
