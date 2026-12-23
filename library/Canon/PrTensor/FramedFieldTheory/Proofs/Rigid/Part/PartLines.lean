/-
Morphisms of the first direction of the part on valid and good cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ComponentFull
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PartRange
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PointProducts
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Predicates
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.Part

/-!
# Morphisms of the part

In the part on classes of cells with units a morphism at `⟨1⟩` of the first direction, between
images of objects of the part, comes from the part exactly when the 1-cells of the edges in its
component are valid.

* `BraidedDualizability.RigidField.lineArrow`: the 1-cell of an edge.
* `BraidedDualizability.RigidField.exists_lineMap_map_eq`, `lineArrow_mem_validMarked`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open HigherCat.HoPoint (arrow)
open BraidedDualizability.FramedPointing (line lineMap)

namespace BraidedDualizability.RigidField

open Reading FramedPart

/-- The shape of 1-cells is the index of an edge of the first direction. -/
theorem arrShape_eq_slice :
    arrShape = (sliceFunctor (0 : Fin 4) (zeroIndex 4)).obj ⦋1⦌ := by
  funext i
  fin_cases i <;> rfl

/-- The 1-cell of an edge of the first direction. -/
abbrev lineArrow {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4} {m : SegalGamma}
    (w : ((line C m) _⦋1⦌) _⦋0⦌) : ((C.obj m).obj (op arrShape)) _⦋0⦌ :=
  ((C.obj m).map (eqToHom arrShape_eq_slice).op).app (op ⦋0⦌) w

/-- The 1-cell of an edge in the image is in the image, and conversely. -/
theorem lineArrow_mem_range_iff {D C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4} (ι : D ⟶ C)
    {m : SegalGamma} (w : ((line C m) _⦋1⦌) _⦋0⦌) :
    lineArrow w ∈ Set.range (((ι.app m).app (op arrShape)).app (op ⦋0⦌)) ↔
      w ∈ Set.range (((lineMap ι m).app (op ⦋1⦌)).app (op ⦋0⦌)) := by
  have key : ∀ {K : Fin 4 → SimplexCategory} (h : arrShape = K)
      (z : ((C.obj m).obj (op K)) _⦋0⦌),
      ((C.obj m).map (eqToHom h).op).app (op ⦋0⦌) z ∈
          Set.range (((ι.app m).app (op arrShape)).app (op ⦋0⦌)) ↔
        z ∈ Set.range (((ι.app m).app (op K)).app (op ⦋0⦌)) := by
    rintro _ rfl z
    rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    exact Iff.rfl
  exact key arrShape_eq_slice w

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {ι : D ⟶ markedSpace P hP R hA}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
      z ∈ cellPart cellShapes
        (cellClasses (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA)) m K)
  (L : CellLaws (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA))
  (hU : CellUnits (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA))
  {hD : IsSegalSpace (line D (1 : ℕ))} {hC : IsSegalSpace (line (markedSpace P hP R hA) (1 : ℕ))}
  {x y : HoPoint hD}

include hι L hU

/-- **A morphism with a valid edge comes from the part.** -/
theorem exists_lineMap_map_eq
    (f : (HoPoint.map (hZ' := hC) (lineMap ι (1 : ℕ))).obj x ⟶
      (HoPoint.map (hZ' := hC) (lineMap ι (1 : ℕ))).obj y)
    {w : ((line (markedSpace P hP R hA) (1 : ℕ)) _⦋1⦌) _⦋0⦌}
    (hw : SSet.π₀.mk w = (arrow f).edgeClass) (hv : lineArrow w ∈ validMarked P hP R hA) :
    ∃ g : x ⟶ y, (HoPoint.map (lineMap ι (1 : ℕ))).map g = f :=
  exists_map_eq_of_mem_range (fun _ => (hι _ _).1) f hw
    ((lineArrow_mem_range_iff ι w).1 (((hι _ _).2 _).2 ((mem_cellPart_arrShape_iff_mem hU L
      (isSymmetricMonoidal_markedSpace hA (isPointAt_of_segal hP))).2 hv)))

/-- **The edges of a morphism of the part are valid.** -/
theorem lineArrow_mem_validMarked (g : x ⟶ y)
    {w : ((line (markedSpace P hP R hA) (1 : ℕ)) _⦋1⦌) _⦋0⦌}
    (hw : SSet.π₀.mk w = (arrow ((HoPoint.map (hZ' := hC) (lineMap ι (1 : ℕ))).map g)).edgeClass) :
    lineArrow w ∈ validMarked P hP R hA :=
  (mem_cellPart_arrShape_iff_mem hU L
    (isSymmetricMonoidal_markedSpace hA (isPointAt_of_segal hP))).1 (((hι _ _).2 _).1
      ((lineArrow_mem_range_iff ι w).2
        (mem_range_of_edgeClass_map (fun _ => (hι _ _).1) g hw)))

end BraidedDualizability.RigidField

end
