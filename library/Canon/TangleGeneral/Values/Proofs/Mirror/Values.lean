import Canon.CobordismGeneral.Values.Proofs.Reverse.Duals
import Canon.TangleGeneral.Values.Proofs.Extension.Classes
import Canon.TangleGeneral.Values.Proofs.Mirror.Plane
import Canon.TangleGeneral.Values.Proofs.Mirror.UnitSquare

/-!
# Values of maps read backwards

A map out of a reflected shape, read backwards, has at a face the value of the given map at the
reflected face.  In a plane invertibility of boxes and units of adjunctions are the same in both
readings.

## Main results

* `TangleGeneral.Values.faceValue_reflectReading`, `pairValue_reflectReading`
* `TangleGeneral.Values.isIso_ofEdge_reverse`: invertible boxes read backwards.
* `TangleGeneral.Values.isUniversalCap_reverse`: universal caps read backwards.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open CobordismGeneral.Values (revDirections cellsRevFirstIso revMap_self revMap_of_ne)

noncomputable section

namespace TangleGeneral.Values

section Face

variable {N : ℕ} {K : Fin N → SimplexCategory} (i : Fin N) {Y : Local.Diagram N} {s : Faces K}

/-- The values of a map read backwards are those at the faces read backwards. -/
theorem faceValue_reflectReading (o : (mapSpace (shape (reflectFaces i s)).toDiagram Y) _⦋0⦌)
    {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) (h : labelledFace f ∈ s)
    (h' : labelledFace (J := J) ((revDirections i).op.map f : op K ⟶ J) ∈ reflectFaces i s) :
    faceValue ((reflectReading i Y s).app (op ⦋0⦌) o) f h =
      faceValue o ((revDirections i).op.map f : op K ⟶ J) h' :=
  adjointIso_inv_app_app i Y (W := (shape s).toDiagram)
    ((mapSpace.precomp (reflectShape i s).hom Y).app (op ⦋0⦌) o) (J := J) (l := op ⦋0⦌)
    (⟨f, h⟩ : ((shape s).toDiagram.obj J).obj (op ⦋0⦌)) (mapSpace.idSimplex (op ⦋0⦌))

end Face

variable {Y : Local.Diagram 2} {s : Faces CobordismLow.Local.pairIndex}

/-- Reading backwards reflects the vertices in the first direction. -/
theorem revOp_map_pairMap {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) :
    ((revDirections (0 : Fin 2)).op.map (pairMap α β) :
      op CobordismLow.Local.pairIndex ⟶ op (cellIndex a b)) =
      pairMap (SimplexCategory.rev.map α) β :=
  Quiver.Hom.unop_inj (funext fun j ↦ match j with
    | 0 => revMap_self (0 : Fin 2) (pairMap α β).unop
    | 1 => revMap_of_ne (0 : Fin 2) (pairMap α β).unop (by decide : (1 : Fin 2) ≠ 0))

/-- The values on the configuration of a map read backwards. -/
theorem pairValue_reflectReading
    (o : (mapSpace (shape (reflectFaces 0 s)).toDiagram Y) _⦋0⦌) {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌)
    (β : ⦋b⦌ ⟶ ⦋2⦌) {α' : ⦋a⦌ ⟶ ⦋3⦌} (e : SimplexCategory.rev.map α = α') {h} {h'} :
    pairValue ((reflectReading 0 Y s).app (op ⦋0⦌) o) α β h = pairValue o α' β h' := by
  subst e
  exact (faceValue_reflectReading 0 o (pairMap α β) h
    ((congrArg (fun f ↦ labelledFace f ∈ reflectFaces 0 s) (revOp_map_pairMap α β)).mpr h')).trans
    (faceValue_congr o (revOp_map_pairMap α β))

variable (Y) in
/-- The cells of a diagram read backwards in the first direction are the cells read backwards. -/
abbrev cellsReverseIso :
    NUpleSimplicialSpace.cells 1 (reverse 0 Y) ≅
      reverseFirst.obj (NUpleSimplicialSpace.cells 1 Y) :=
  cellsRevFirstIso (0 : Fin 2) Y rfl

/-- An invertible box is invertible read backwards. -/
theorem isIso_ofEdge_reverse {e : ((NUpleSimplicialSpace.cells 1 Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (h : (HoArrow.ofEdge e).IsIso) :
    (HoArrow.ofEdge (X := NUpleSimplicialSpace.cells 1 (reverse 0 Y) _⦋1⦌) e).IsIso := by
  have := h.map (X := (reverseFirst.obj (NUpleSimplicialSpace.cells 1 Y)) _⦋1⦌)
    ((cellsReverseIso Y).inv.app (op ⦋1⦌))
  exact (congrArg HoArrow.IsIso (HoArrow.map_ofEdge _ _)).mp this

/-- A square carrying a unit carries one read backwards. -/
theorem isUniversalCap_reverse (hY : IsPlane Y)
    {y : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram (reverse 0 Y)) _⦋0⦌}
    {y₀ : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram Y) _⦋0⦌}
    (hb : capBox y = capBox y₀) (ht : capTop y = capTop y₀) (h : IsUniversalCap hY y₀) :
    IsUniversalCap hY.reverse y := by
  have h' := (isUnitSquare_reverseFirst hY.isSegalSpace_row hY.isSegalSpace_column h).map
    (cellsReverseIso Y).inv hY.reverse.isSegalSpace_row hY.reverse.isSegalSpace_column
  unfold IsUniversalCap
  rw [hb, ht]
  exact h'

end TangleGeneral.Values
