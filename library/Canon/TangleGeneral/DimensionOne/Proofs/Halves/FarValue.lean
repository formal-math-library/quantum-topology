import Canon.TangleGeneral.DimensionOne.Proofs.AlignedPairs
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.CellInvertible
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.OuterValues
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Pinned
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ShapeBoundary

/-!
# The values at the far end of the paths of births

The part of the boundary of a birth at the far end of the edge lies in the outer part of its
shape, so its value is read from configurations.  At the cell there it is a configuration with
intervals of time, so it is invertible in the plane.

## Main definitions

* `TangleGeneral.DimensionOne.farToOuter k`: the far part of the boundary in the outer part.
* `TangleGeneral.DimensionOne.farOuterValue`: its value at a capped configuration.

## Main results

* `TangleGeneral.DimensionOne.farToOuter_comp`: it is the boundary in the shape.
* `TangleGeneral.DimensionOne.isIso_cellValue_farOuterValue`: **the far value is invertible.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord
open HigherCat.Bridge
open SSet.stdSimplex (asOrderHom)
open CartesianMonoidalCategory (lift)
open CobordismGeneral.Generation (cubeIndex)
open TangleGeneral.Local (Sub nonSpanning)
open TangleGeneral.Generation (relBoundary forgetSign IsOnBoundary cellIndex_eq_cubeIndex)
open TangleGeneral.Values (plane endPart endPart_le_boundary mem_endPart_iff farCell IsPlane)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ}

/-- At the far end, or missing an end of the cell, the boundary lands in the sides. -/
theorem mem_birthShapeOuter_doubleTimeMap {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ}
    {z : ((representable.{0} (cellIndex (k + 1) (k + 1)) ⋙ tensorRight Δ[1]).obj K).obj l}
    (h : (relBoundary (cellIndex (k + 1) (k + 1)) (endPart 1)).Mem z) :
    (birthShapeOuter k).Mem (((doubleTimeMap k).app K).app l z) := by
  obtain ⟨⟨g⟩, w⟩ := z
  refine Or.inr ⟨fun x ↦ ?_, ?_⟩
  · change ((g (Fin.last k)).toOrderHom x : ℕ) * timeFactor k (Fin.last k) ≠ 1
    rw [timeFactor, if_pos rfl]
    omega
  rcases h with h | h
  · rw [IsOnBoundary, mem_representableBoundaryPresheaf_iff] at h
    obtain ⟨i, hi⟩ := h
    refine Or.inr ⟨i, by_contra fun hn ↦ hi fun y ↦ ?_⟩
    rw [not_or, not_not, not_not] at hn
    have hy := y.isLt
    have hc : (cellIndex (k + 1) (k + 1) i).len = 1 := by simp [cellIndex, Nat.le_of_lt_succ i.2]
    have hpos : 0 < timeFactor k i := by rw [timeFactor]; split_ifs <;> norm_num
    have h₀ : ((g i).toOrderHom 0 : ℕ) * timeFactor k i = 0 := congrArg Fin.val hn.1
    have h₁ : ((g i).toOrderHom (Fin.last _) : ℕ) * timeFactor k i = timeFactor k i :=
      (congrArg Fin.val hn.2).trans (len_longCell_eq_timeFactor k i)
    rcases (show (y : ℕ) = 0 ∨ (y : ℕ) = 1 by omega) with hy | hy
    · exact ⟨0, Fin.ext (((Nat.mul_eq_zero.1 h₀).resolve_right hpos.ne').trans hy.symm)⟩
    · exact ⟨_, Fin.ext ((Nat.eq_of_mul_eq_mul_right hpos (h₁.trans (one_mul _).symm)).trans
        hy.symm)⟩
  · exact Or.inl ((mem_endPart_iff w).1 h)

variable (k) in
/-- **The far part of the boundary, in the outer part of the shape.** -/
def farToOuter :
    (relBoundary (cellIndex (k + 1) (k + 1)) (endPart 1)).toDiagram ⟶
      (birthShapeOuter k).toDiagram :=
  Sub.lift ((relBoundary (cellIndex (k + 1) (k + 1)) (endPart 1)).ι ≫ doubleTimeMap k)
    (birthShapeOuter k) fun z ↦ mem_birthShapeOuter_doubleTimeMap z.2

/-- It is the boundary in the shape. -/
theorem farToOuter_comp :
    Sub.homOfLE (Generation.relBoundary_mono _ (endPart_le_boundary 1)) ≫ boundaryToShape k =
      farToOuter k ≫ Sub.homOfLE ((birthShapeOuter_le k).trans (birthShapeSplit_le k)) :=
  rfl

section Value

variable {j : ℕ} {Z : Local.Diagram (j + 1 + 1)}
  (v : (pullback (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z) : SSet.{0}) _⦋0⦌)

/-- **The value at the far end of the paths**, read from configurations. -/
abbrev farOuterValue :
    (mapSpace (relBoundary (cellIndex (j + 1 + 1) (j + 1 + 1)) (endPart 1)).toDiagram Z) _⦋0⦌ :=
  (mapSpace.precomp (farToOuter (j + 1)) Z).app _ ((outerReading (j + 1) Z).app _ v)

/-- The configurations over the simplices at a vertex, in two colours. -/
abbrev twoColouredAt : (mapSpace (timedLabelled (basePlanes (j + 1) Bool)) Z) _⦋0⦌ :=
  (pullback.snd (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z) ≫ pullback.fst _ _ ≫
    CartesianMonoidalCategory.snd _ _ ≫ twoColoured (j + 1) Z).app _ v

/-- A reading at a vertex is the value of its configurations in two colours. -/
theorem shapeReading_app_vertex {X : Local.Diagram (j + 1 + (0 + 1))}
    (y : X ⋙ tensorRight (signedTurns (j + 1)) ⟶
      timedLabelled (basePlanes (j + 1) Bool)) :
    (shapeReading (forgetSign 0 (j + 1)) Z y).app _ v = (mapSpace.precomp (Local.insertAt _
      ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v) ≫ y) Z).app _
        (twoColouredAt v) := by
  have e : SSet.const (X := Δ[0]) v ≫ shapeReading (forgetSign 0 (j + 1)) Z y =
      SSet.const (twoColouredAt v) ≫ mapSpace.precomp (Local.insertAt _
        ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v) ≫ y) Z := by
    rw [shapeReading, CartesianMonoidalCategory.comp_lift_assoc, SSet.const_comp, SSet.const_comp]
    exact lift_const_valueAt _ _ _
  rw [SSet.const_comp, SSet.const_comp] at e
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv e

/-- The outer reading at a vertex is the value of its configurations on the outer part. -/
theorem outerReading_app_vertex :
    (outerReading (j + 1) Z).app _ v = (mapSpace.precomp (Local.insertAt _
      ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v) ≫
        outerConfigurations (j + 1)) Z).app _ (twoColouredAt v) :=
  shapeReading_app_vertex v _

/-- Values at the cell read through configurations with intervals of time are invertible. -/
theorem isIso_cellValue_timedLabelled {q : Fin (j + 2) → SimplexCategory}
    (hq : q = cubeIndex (j + 2)) {Y : Local.Diagram (j + 2)} (hY : IsPlane (plane j Y))
    {P : Type} [TopologicalSpace P]
    {a : C(P, RealGrassmannian (0 + (j + 1))
      (EuclideanSpace ℝ (Fin 0 ⊕ Fin ((j + 1) + 0))))}
    (n : HigherCat.representable.{0} q ⟶ timedLabelled (k := j + 1) (n := 0) a)
    (w : (mapSpace (timedLabelled (k := j + 1) (n := 0) a) Y) _⦋0⦌) :
    (HoArrow.ofEdge (X := NUpleSimplicialSpace.cells 1 (plane j Y) _⦋1⦌)
      ((mapSpace.precomp n Y ≫ cellValue hq Y).app (op ⦋0⦌) w)).IsIso := by
  subst hq
  exact isIso_cubeValue_timedLabelled hY n w

/-- **The far value is invertible in the plane.** -/
theorem isIso_cellValue_farOuterValue (hY : IsPlane (plane j Z)) :
    (HoArrow.ofEdge (X := NUpleSimplicialSpace.cells 1 (plane j Z) _⦋1⦌)
      ((mapSpace.precomp (farCell (cellIndex (j + 1 + 1) (j + 1 + 1)) 1) Z ≫
        cellValue (cellIndex_eq_cubeIndex j) Z).app (op ⦋0⦌) (farOuterValue v))).IsIso := by
  let f := pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)
  have e : (mapSpace.precomp (farCell (cellIndex (j + 1 + 1) (j + 1 + 1)) 1) Z ≫
      cellValue (cellIndex_eq_cubeIndex j) Z).app (op ⦋0⦌) (farOuterValue v) =
      (mapSpace.precomp (farCell (cellIndex (j + 1 + 1) (j + 1 + 1)) 1 ≫ farToOuter (j + 1) ≫
          Local.insertAt _ (f.app _ v) ≫ outerConfigurations (j + 1)) Z ≫
        cellValue (cellIndex_eq_cubeIndex j) Z).app (op ⦋0⦌) (twoColouredAt v) := by
    simp only [farOuterValue, outerReading_app_vertex, f, Canon.mapSpace.precomp_comp,
      Category.assoc, NatTrans.comp_app_apply]
  rw [e]
  exact isIso_cellValue_timedLabelled _ hY _ _

end Value

end TangleGeneral.DimensionOne
