/-
The points over the pins with marked cells in a part.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.FibreRange
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.FibreWitness

/-!
# The points over the pins over a part

For a part of the marked space the points over the pins with marked cells in the part include
into all points over the pins, over the marks. A 2-cell with sides over the part lies over it
exactly when its marked cell is good.

* `BraidedDualizability.RigidField.pinFibreOver`, `pinFibreIncl`, `pinFibreSnd`: the spaces and
  maps.
* `BraidedDualizability.RigidField.markOf_pinFibreIncl_fibrePinned`,
  `isComponentInclusion_and_mem_range_pinFibreIncl`: the marks and the 2-cells.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismProgram.Noncompact

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} (hA : IsSymmetricMonoidal A)
  (θ : labelledPins (endMark P hP R) ⟶
    ((repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).obj (1 : ℕ)).cells 1)
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (ι : D ⟶ markedSpace P hP R hA)

variable (P hP R) in
/-- The projection on cells, from the marked space. -/
abbrev spaceCellsMap (hA : IsSymmetricMonoidal A) :
    ((markedSpace P hP R hA).obj (1 : ℕ)).cells 1 ⟶
      ((repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).obj (1 : ℕ)).cells 1 :=
  markedCellsMap P hP R hA

/-- The points over the pins with marked cells in the part. -/
abbrev pinFibreOver : SimplicialObject (SimplicialObject SSet.{u + 1}) :=
  hoPullbackRows θ (Bridge.cellsMap 1 (ι.app (1 : ℕ)) ≫ spaceCellsMap P hP R hA)

/-- Their inclusion into the points over the pins. -/
abbrev pinFibreIncl : pinFibreOver hA θ ι ⟶ pinFibre hA θ :=
  fibreInclusion θ (spaceCellsMap P hP R hA) (Bridge.cellsMap 1 (ι.app (1 : ℕ)))

/-- The marked cell of a point over the pins. -/
abbrev pinFibreSnd : pinFibre hA θ ⟶ ((markedSpace P hP R hA).obj (1 : ℕ)).cells 1 :=
  hoPullbackRows.snd θ (markedCellsMap P hP R hA)

/-- Their marks: the labels. -/
abbrev pinFibreOverMark :
    (pinFibreOver hA θ ι) _⦋0⦌ ⟶ discreteSpace (((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌) :=
  fibreMark (labelMark (endMark P hP R)) θ
    (Bridge.cellsMap 1 (ι.app (1 : ℕ)) ≫ spaceCellsMap P hP R hA)

variable {hA θ ι}

/-- Marks read through equal composites. -/
theorem markOf_mapPoint_comp {E W W' : SimplicialObject (SimplicialObject SSet.{u + 1})}
    {S : Type (u + 1)} (σE : E _⦋0⦌ ⟶ discreteSpace S) {i : W' ⟶ W} {q : W ⟶ E} {q' : W' ⟶ E}
    (h : i ≫ q = q') (x : levelPoint W' 0) :
    markOf (q.app (op ⦋0⦌) ≫ σE) (mapPoint i x) = markOf (q'.app (op ⦋0⦌) ≫ σE) x := by
  subst h
  rfl

/-- The inclusion keeps the pins. -/
theorem pinFibreIncl_pinFibrePin :
    pinFibreIncl hA θ ι ≫ pinFibrePin hA θ = hoPullbackRows.fst θ
      (Bridge.cellsMap 1 (ι.app (1 : ℕ)) ≫ spaceCellsMap P hP R hA) :=
  fibreInclusion_fst θ (spaceCellsMap P hP R hA) (Bridge.cellsMap 1 (ι.app (1 : ℕ)))

/-- The inclusion keeps the marks. -/
theorem markOf_pinFibreIncl (x : levelPoint (pinFibreOver hA θ ι) 0) :
    markOf (pinFibreMark hA θ) (mapPoint (pinFibreIncl hA θ ι) x) =
      markOf (pinFibreOverMark hA θ ι) x :=
  markOf_mapPoint_comp (labelMark (endMark P hP R)) (i := pinFibreIncl hA θ ι)
    (q := pinFibrePin hA θ) (q' := hoPullbackRows.fst θ
      (Bridge.cellsMap 1 (ι.app (1 : ℕ)) ≫ spaceCellsMap P hP R hA)) pinFibreIncl_pinFibrePin x

/-- The marks go to the ends. -/
theorem markOf_pinFibreIncl_fibrePinned (x : levelPoint (pinFibreOver hA θ ι) 0) :
    markOf (pinnedMark _) (mapPoint (pinFibreIncl hA θ ι ≫ fibrePinned hA θ) x) =
      endMark P hP R (markOf (pinFibreOverMark hA θ ι) x) :=
  (markOf_fibrePinned hA θ (mapPoint (pinFibreIncl hA θ ι) x)).trans
    (congrArg _ (markOf_pinFibreIncl x))

/-- **The inclusion is a component inclusion with exactly the good cells between its sides.** -/
theorem isComponentInclusion_and_mem_range_pinFibreIncl
    (hM : IsSymmetricMonoidal (markedSpace P hP R hA))
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K))
    (hU : CellUnits (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA))
    (L : CellLaws (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA))
    (hr : ∀ m K z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
      z ∈ cellPart cellShapes
        (cellClasses (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA)) m K) :
    (∀ a b, IsComponentInclusion (((pinFibreIncl hA θ ι).app a).app b)) ∧
      ∀ c : (((pinFibre hA θ) _⦋1⦌) _⦋1⦌) _⦋0⦌,
        edgeSource ((pinFibre hA θ) _⦋1⦌) c ∈
          Set.range ((((pinFibreIncl hA θ ι).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) →
        edgeTarget ((pinFibre hA θ) _⦋1⦌) c ∈
          Set.range ((((pinFibreIncl hA θ ι).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) →
        (c ∈ Set.range ((((pinFibreIncl hA θ ι).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)) ↔
          c ∈ cellsPreimage (pinFibreSnd hA θ) (goodMarked P hP R hA)) :=
  isComponentInclusion_and_mem_range_iff_of_eq θ (spaceCellsMap P hP R hA) hι hU L hM hr
    (W := pinFibre hA θ) rfl (i := pinFibreIncl hA θ ι) HEq.rfl (s := pinFibreSnd hA θ) HEq.rfl

end BraidedDualizability.RigidField

end
