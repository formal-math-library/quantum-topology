import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedPaths
import Canon.TangleGeneral.Values.Proofs.Classes
import Canon.TangleGeneral.Values.Proofs.Exchange.Columns

/-!
# The configurations of the exchange in a solid

A solid gives a trisimplicial space which meets what the exchange of a handle asks: it is Segal,
its rows are complete, the ends of the rows over an edge restrict by trivial fibrations, and the
morphisms over an edge are adjointable when the solid admits adjoints.  A unit square over an
edge is a unit square of the edge plane, so a corner of the configuration of a cancelling pair
read there with that box and triangle is a universal cap.

## Main results

* `TangleGeneral.Values.IsSolid.isTripleSegal`, `IsSolid.isCompleteSegalSpace_tripleRow`,
  `IsSolid.rlp_tripleCells_edge`, `IsSolid.isAdjointable_tripleCells_edge`: the conditions of the
  exchange.
* `TangleGeneral.Values.IsSolid.mk_mem_capClasses_of_forget`: **the corner of an exchange is a
  universal cap.**
* `TangleGeneral.Values.mem_capClasses_plane_of_solid`: classes of the solid of a target.
-/

open CategoryTheory Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo
open CobordismGeneral.Exchange (tripleCells chainFibre edgeShape chainForget Objects IsTripleSegal
  isTripleSegal_tripleCells)
open CobordismGeneral.Values (consIndex)
open Simplicial
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

namespace IsSolid

variable {Z : Local.Diagram 3} (hZ : IsSolid Z)

include hZ

/-- A solid is Segal in its three directions. -/
theorem isTripleSegal : IsTripleSegal (tripleCells Z) :=
  isTripleSegal_tripleCells hZ.segal.1

/-- The rows of a solid are complete. -/
theorem isCompleteSegalSpace_tripleRow (k a : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace (((tripleCells Z).obj k).obj a) :=
  CobordismGeneral.DualPart.isCompleteSegalSpace_cellsAt_row (by omega) (by omega) (hZ.complete 1)
    k a

/-- The ends of the rows over an edge of the first direction restrict by trivial fibrations. -/
theorem rlp_tripleCells_edge (j : Fin 2) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((((tripleCells Z).obj (op ⦋1⦌)) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op) := by
  have hj : Function.Injective (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).toOrderHom :=
    Function.injective_of_subsingleton (α := Fin 1) _
  refine rlp_map_of_mono hZ.fibrant _ (fun i => ?_) ?_
  · fin_cases i
    exacts [inferInstanceAs (Mono (𝟙 (⦋1⦌ : SimplexCategory))),
      inferInstanceAs (Mono (𝟙 (⦋0⦌ : SimplexCategory))),
      SimplexCategory.mono_iff_injective.2 hj]
  · refine CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (hZ.segal.2 (1 : Fin 3)) _
      (fun m hm => ?_) rfl rfl
    obtain rfl : m = 0 := Fin.ext (by have := Fin.lt_def.1 hm; simp at this; omega)
    exact inferInstanceAs (IsIso (𝟙 (⦋1⦌ : SimplexCategory)))

/-- Over an edge every morphism is adjointable when the solid admits adjoints. -/
theorem isAdjointable_tripleCells_edge (hA : AdmitsAdjoints 2 Z)
    (f : levelPoint ((tripleCells Z).obj (op ⦋1⦌)) 1) :
    DualPart.IsAdjointable ((tripleCells Z).obj (op ⦋1⦌)) f := by
  have h := (hZ.isAdjointable_edgePlane hA (mapPoint (tripleSlice Z).hom f)).map
    (tripleSlice Z).inv
  have he : mapPoint (tripleSlice Z).inv (mapPoint (tripleSlice Z).hom f) = f :=
    congrArg (fun s => mapPoint s f) (tripleSlice Z).hom_inv_id
  rwa [he] at h

/-- **The corner of an exchange is a universal cap**: a map out of the corner in the component of
one whose box and triangle are those of a unit square over an edge, with the paths forgotten. -/
theorem mk_mem_capClasses_of_forget {x : Objects (tripleCells Z)} {x' : Objects (tripleCells Z)}
    {T : ((((chainFibre (tripleCells Z)).obj (edgeShape x x')) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {L : levelPoint ((chainFibre (tripleCells Z)).obj (edgeShape x x')) 2}
    (h : DualPart.IsUnitSquare (hZ.isTripleSegal.row (op ⦋1⦌))
      (hZ.isTripleSegal.column (op ⦋1⦌))
      (DualPart.imageAt (chainForget (edgeShape x x')) T)
      (mapPoint (chainForget (edgeShape x x')) L))
    {y y' : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram (edgePlane Z)) _⦋0⦌}
    (hbox : DualPart.imageAt (forgetPlane x x') T = capBox y)
    (htop : mapPoint (forgetPlane x x') L = capTop y)
    (e : SSet.π₀.mk y = SSet.π₀.mk y') :
    SSet.π₀.mk y' ∈ capClasses hZ.isPlane_edgePlane := by
  refine ⟨y, e, ?_⟩
  rw [IsUniversalCap, ← hbox, ← htop]
  exact DualPart.IsUnitSquare.map h (tripleSlice Z).hom
    hZ.isPlane_edgePlane.isSegalSpace_row hZ.isPlane_edgePlane.isSegalSpace_column

end IsSolid

/-- Universal caps of the edge plane of the solid of a target are those of its plane. -/
theorem mem_capClasses_plane_of_solid {j : ℕ} {C : Local.Diagram (j + 3)}
    (hY : IsPlane (plane (j + 1) C)) (hZ : IsSolid (solid j C))
    {c : SSet.π₀ (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram
      (edgePlane (solid j C)))}
    (h : c ∈ capClasses hZ.isPlane_edgePlane) :
    SSet.mapπ₀ (mapSpace.postcomp _ (eqToHom (edgePlane_solid j C))) c ∈ capClasses hY :=
  π₀_mk_postcomp_mem_capClasses _ hY h

end TangleGeneral.Values
