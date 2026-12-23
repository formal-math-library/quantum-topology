/-
Adjoints of the arrows of a part of a complete space.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointPairs
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.AdjointFull
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.DualsPart

/-!
# Adjoints of the arrows of a part of a complete space

Every 1-cell of a fold Segal space is, up to a path, an arrow between two objects. So along a map
into a complete space which is full and injective on cells the 1-cells have adjoints up to paths
as soon as, for every arrow, the arrow below has both adjoints among the arrows below of arrows.

## Main results

* `BraidedDualizability.FramedPart.exists_pinHom_edge`: 1-cells are pinned arrows.
* `BraidedDualizability.FramedPart.admitsAdjointCells_one_of_markedHom`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras
open BraidedDualizability.Reading
open TensorCat.TCPresentation (homSpaceArrow)
open scoped Bicategory

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{u} (n + 2)}

/-- A point of the 1-cells is, up to a path, the edge of a pinned arrow between two objects. -/
theorem exists_pinHom_edge (hX : IsNFoldSegal X') (w : levelPoint (X'.cells 1) 1) :
    ∃ (x y : X'.Obj) (d : (X'.homSpace x y).Obj), SSet.π₀.mk (mapPoint (pinnedι (X'.cells 1))
      (((pinHom X' x y).app (op ⦋0⦌)).app (op ⦋0⦌) ((X'.homSpace x y).objZero d))) =
        SSet.π₀.mk w := by
  obtain ⟨x, y, z, hz⟩ := exists_homSpace_lift_of_isNFoldSegal hX ((onePlace n).obj ⦋0⦌)
    ((placeMap X' (op ⦋1⦌) (op ⦋0⦌)).app (op ⦋0⦌) w)
  obtain ⟨d, hd⟩ := objZero_surjective (X'.homSpace x y) z
  refine ⟨x, y, d, congrArg SSet.π₀.mk ?_⟩
  rw [hd]
  refine (congrArg (fun t => t.app (op ⦋0⦌) z) (hoPullback.map_fst
    ((cellsLevel X' (op ⦋1⦌)).app (op ⦋0⦌))
    ((marksPoint X' (a := 1) ![levelObject x, levelObject y]).app (op ⦋0⦌))
    ((endsBack X').app (op ⦋0⦌))
    (congrArg (fun t => t.app (op ⦋0⦌)) (ends_comp_endsBack X'))
    (congrArg (fun t => t.app (op ⦋0⦌)) (objPoints_comp_endsBack X' x y)))).trans ?_
  exact (congrArg (((cellsLevel X' (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) hz).trans
    (congrArg (fun t => ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) w) (cellsPlace X').hom_inv_id)

/-- The pinned edge of an arrow, as a 1-morphism between the marks of its ends. -/
noncomputable def pinnedArrow (hX : IsNUpleSegal X') {x y : X'.Obj}
    (d : (X'.homSpace x y).Obj) :
    (⟨levelObject x⟩ : MarkedBicat (isMarked_pinned (isSegalSpace_oneCells_row hX)
      (isSegalSpace_oneCells_column hX))) ⟶ ⟨levelObject y⟩ where
  edge := ((pinHom X' x y).app (op ⦋0⦌)).app (op ⦋0⦌) ((X'.homSpace x y).objZero d)
  start_eq := (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) _ (0 : Fin 1)).trans
    (congrFun (marksOf_pinHom X' x y _) 0)
  end_eq := (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) _ (0 : Fin 1)).trans
    (congrFun (marksOf_pinHom X' x y _) 1)

/-- The image of the pinned edge of an arrow is that of the image of the arrow. -/
theorem mapPoint_edge_pinnedArrow (hX : IsCompleteNFoldSegal X) (hX' : IsNUpleSegal X')
    (F : X' ⟶ X) {x y : X'.Obj} (d : (X'.homSpace x y).Obj) :
    mapPoint (pinnedMap (Bridge.cellsMap 1 F)) (pinnedArrow hX' d).edge =
      ((markedHom hX _ _).obj (hoCat.mk (objMap (homSpaceMap F x y) d))).edge := by
  have h : mapPoint (pinnedMap (Bridge.cellsMap 1 F)) (pinnedArrow hX' d).edge =
      ((zeroSliceMap' (homSpaceMap F x y) ≫ pinHom X (objMap F x) (objMap F y)).app
        (op ⦋0⦌)).app (op ⦋0⦌) ((X'.homSpace x y).objZero d) := by
    rw [pinHom_comp_pinnedMap]
    rfl
  refine h.trans ((comp_app_app_apply _ _ _).trans ?_)
  rw [edge_markedHom]
  refine congrArg (((pinHom X _ _).app (op ⦋0⦌)).app (op ⦋0⦌)) ?_
  exact congrArg (fun e => e.app (op ⦋0⦌) d)
    ((homSpaceMap F x y).naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)

/-- **Adjoints of the arrows of a part.** Along a map into a complete space, full and injective
on cells, the 1-cells have adjoints up to paths when every arrow below of an arrow has both
adjoints among them. -/
theorem admitsAdjointCells_one_of_markedHom (hX : IsCompleteNFoldSegal X) (hX' : IsNFoldSegal X')
    (F : X' ⟶ X) (hinj : InjectiveOnCells (Bridge.cellsMap 1 F))
    (hfull : FullOnCells (Bridge.cellsMap 1 F))
    (h : ∀ (x y : X'.Obj) (d : (X'.homSpace x y).Obj),
      (∃ d' : (X'.homSpace y x).Obj, Nonempty
        ((markedHom hX _ _).obj (hoCat.mk (objMap (homSpaceMap F x y) d)) ⊣
          (markedHom hX _ _).obj (hoCat.mk (objMap (homSpaceMap F y x) d')))) ∧
      ∃ d' : (X'.homSpace y x).Obj, Nonempty
        ((markedHom hX _ _).obj (hoCat.mk (objMap (homSpaceMap F y x) d')) ⊣
          (markedHom hX _ _).obj (hoCat.mk (objMap (homSpaceMap F x y) d)))) :
    AdmitsAdjointCells (X'.cells 1) := by
  intro w
  obtain ⟨x, y, d, hd⟩ := exists_pinHom_edge hX' w
  have := hinj.faithful (hr' := isSegalSpace_oneCells_row hX'.1)
    (hc' := isSegalSpace_oneCells_column hX'.1) (hr := isSegalSpace_oneCells_row hX.1.1)
    (hc := isSegalSpace_oneCells_column hX.1.1)
  let G := (pinnedMarkMap (Bridge.cellsMap 1 F) (isSegalSpace_oneCells_row hX'.1)
    (isSegalSpace_oneCells_column hX'.1) (isSegalSpace_oneCells_row hX.1.1)
    (isSegalSpace_oneCells_column hX.1.1)).pseudofunctor
  have image : ∀ {x y : X'.Obj} (d : (X'.homSpace x y).Obj),
      SSet.π₀.mk ((markedHom hX _ _).obj (hoCat.mk (objMap (homSpaceMap F x y) d))).edge =
        SSet.π₀.mk (G.map (pinnedArrow hX'.1 d)).edge :=
    fun d => congrArg SSet.π₀.mk (mapPoint_edge_pinnedArrow hX hX'.1 F d).symm
  refine hasAdjointCells_pinnedι_of_adjunctions (hrows := isSegalSpace_oneCells_row hX'.1)
    (hcols := isSegalSpace_oneCells_column hX'.1) (f := pinnedArrow hX'.1 d) hd ?_ ?_
  · obtain ⟨d', ⟨adj⟩⟩ := (h x y d).1
    obtain ⟨adj'⟩ := nonempty_adjunction_of_π₀_eq (hrows := isSegalSpace_oneCells_row hX.1.1)
      (hcols := isSegalSpace_oneCells_column hX.1.1) adj (image d) (image d')
    exact ⟨_, (hfull.liftsAdjunction (f := pinnedArrow hX'.1 d)
      (g := pinnedArrow hX'.1 d') adj').nonempty_adjunction G⟩
  · obtain ⟨d', ⟨adj⟩⟩ := (h x y d).2
    obtain ⟨adj'⟩ := nonempty_adjunction_of_π₀_eq (hrows := isSegalSpace_oneCells_row hX.1.1)
      (hcols := isSegalSpace_oneCells_column hX.1.1) adj (image d') (image d)
    exact ⟨_, (hfull.liftsAdjunction (f := pinnedArrow hX'.1 d')
      (g := pinnedArrow hX'.1 d) adj').nonempty_adjunction G⟩

end BraidedDualizability.FramedPart
