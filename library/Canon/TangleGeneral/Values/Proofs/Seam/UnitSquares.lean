import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedSlabs
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerAdjunction
import Canon.TangleGeneral.Values.Proofs.Classes
import Canon.TangleGeneral.Values.Proofs.Seam.Adjoints

/-!
# Universal caps along a seam

A square with idle bottom onto the long side of a triangle has pins at which the bottom is an
identity.  So along a seam into a plane such a square carries a unit as soon as its image does,
and a map out of the corner with idle bottom is a universal cap exactly when its image is one.

## Main results

* `TangleGeneral.Values.exists_pins_of_idle_bottom`
* `TangleGeneral.Values.IsSeam.isUniversalCap_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace TangleGeneral.Values

/-- A square with idle bottom onto the long side of a triangle has pins at which its bottom is an
identity and its sides are named. -/
theorem exists_pins_of_idle_bottom {W : SimplicialObject (SimplicialObject SSet.{0})}
    (hrows : ∀ a, IsSegalSpace (W.obj a))
    (hcols : ∀ b, IsSegalSpace (W ⋙ (evaluation _ _).obj b))
    (hW : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((W _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))
    {U : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint W 2} {x : levelPoint W 0}
    (hbot : SSet.π₀.mk (((W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) U) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x))
    (htop : edgeTarget (W _⦋1⦌) U = edgeOf W z 0 2) :
    ∃ (L : levelPoint (pinned W) 2) (P : levelPoint (pinned W) 1)
      (k : ((pinned W _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (w : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned W) P 0 1)
        (edgeOf (pinned W) L 0 2))
      (a b : MarkedBicat (isMarked_pinned hrows hcols)) (f : a ⟶ b) (g : b ⟶ a)
      (α : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned W) L 0 1) f.edge)
      (β : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned W) L 1 2) g.edge)
      (φ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned W) P 0 1) (idArr a).edge),
      IsIso α ∧ IsIso β ∧ IsIso φ ∧ mapPoint (pinnedι W) L = z ∧ imageAt (pinnedι W) k = U ∧
        HoPoint.arrow w = HoArrow.ofEdge k := by
  -- the bottom, near the degenerate pinned edge on a marked point
  let p₀ : levelPoint (pinned W) 1 := levelMap (SimplexCategory.σ (0 : Fin 1)) (markedPoint x)
  have hp₀ : mapPoint (pinnedι W) p₀ = levelMap (SimplexCategory.σ (0 : Fin 1)) x :=
    (levelMap_mapPoint (pinnedι W) _ _).symm.trans
      (congrArg (levelMap _) (mapPoint_pinnedι_markedPoint x))
  have := (hrows (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  let hK : IsSegalSpace (constSimplicialSpace ((W _⦋1⦌) _⦋0⦌)) := isSegalSpace_const _
  obtain ⟨δ⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hK) (p := ⟨mapPoint (pinnedι W) p₀⟩)
    (q := ⟨((W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) U⟩)
    ((congrArg SSet.π₀.mk hp₀).trans hbot.symm)
  obtain ⟨P, -, -, -, hP, hPe⟩ := exists_pinned_transport hrows hcols p₀ (HoPoint.arrow δ.hom) rfl
  replace hP : mapPoint (pinnedι W) P =
      ((W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) U := hP
  -- the columns and the square
  have col : ∀ i : Fin 2, ∃ c : ((pinned W _⦋0⦌) _⦋1⦌) _⦋0⦌,
      (((pinnedι W).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c =
        (vertexApp W (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) U ∧
      ((pinned W _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) c =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) P := fun i =>
    exists_pinned_column (Y := W) _ (hW 0) _ _ ((levelMap_mapPoint (pinnedι W) _ P).symm.trans
      ((congrArg (levelMap _) hP).trans (levelMap_vertex_row U i 0)))
  choose c hc hct using col
  obtain ⟨k, hk, hkv⟩ := exists_pinned_grid U c hc
  have hkP : edgeSource (pinned W _⦋1⦌) k = P :=
    pinned_point_ext (((rowAt_imageAt (pinnedι W) _ k).symm.trans (congrArg (rowAt _) hk)).trans
      hP.symm) fun u => (levelMap_vertex_row k u 0).trans ((congrArg
        (((pinned W _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌))
          (hkv u)).trans (hct u))
  let T := edgeTarget (pinned W _⦋1⦌) k
  have hT : mapPoint (pinnedι W) T = edgeOf W z 0 2 :=
    ((rowAt_imageAt (pinnedι W) _ k).symm.trans (congrArg (rowAt _) hk)).trans htop
  obtain ⟨L, hL, hLT, hL₀, -, hL₂⟩ :=
    exists_pinned_triangle z hT (mapPoint_pinnedι_markedPoint _)
  -- the marks
  let h := isMarked_pinned hrows hcols
  let a : MarkedBicat h := ⟨markAt (pinnedMark W) L 0⟩
  let b : MarkedBicat h := ⟨markAt (pinnedMark W) L 1⟩
  have mP : ∀ u : Fin 2, markAt (pinnedMark W) P u = markOf (pinnedMark W) (markedPoint x) :=
    fun u => (IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ hPe)).trans
      (congrArg (markOf _) (levelMap_const_levelMap_σ _ u))
  have mk : ∀ u : Fin 2, markAt (pinnedMark W) T u = markAt (pinnedMark W) P u := fun u =>
    (congrArg (markOf _) (levelMap_vertex_row k u 1)).trans ((markOf_column _ 1 0).trans
      ((congrArg (markOf _) (levelMap_vertex_row k u 0)).symm.trans
        (congrArg (fun t => markAt (pinnedMark W) t u) hkP)))
  have m₀ : markAt (pinnedMark W) L 0 = markAt (pinnedMark W) P 0 :=
    (congrArg (markOf _) hL₀).trans (mk 0)
  have m₂ : markAt (pinnedMark W) L 2 = a.mark :=
    (congrArg (markOf _) hL₂).trans ((mk 1).trans ((mP 1).trans ((mP 0).symm.trans m₀.symm)))
  let f : a ⟶ b := ⟨edgeOf (pinned W) L 0 1,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).1,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).2⟩
  let g : b ⟶ a := ⟨edgeOf (pinned W) L 1 2,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).1,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).2).trans m₂⟩
  let P' : a ⟶ a := ⟨edgeOf (pinned W) P 0 1,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex P (by decide)).1).trans m₀.symm,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex P (by decide)).2).trans
      ((mP 1).trans ((mP 0).symm.trans m₀.symm))⟩
  obtain ⟨i⟩ := nonempty_iso_id_of_π₀_mk_eq_σ P' (markedPoint x)
    ((congrArg SSet.π₀.mk (CobordismLow.DimensionTwo.DualPart.edgeOf_self P)).trans hPe)
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 1) (HoArrow.ofEdge k)
    (p := ⟨edgeOf (pinned W) P 0 1⟩) (q := ⟨edgeOf (pinned W) L 0 2⟩)
    (hkP.trans (CobordismLow.DimensionTwo.DualPart.edgeOf_self P).symm) hLT.symm
  exact ⟨L, P, k, w, a, b, f, g, 𝟙 _, 𝟙 _, i.hom, inferInstance, inferInstance, inferInstance,
    hL, hk, hw⟩

variable {Y Z : Local.Diagram 2} {c : Y ⟶ Z}

/-- The square of the corner lies onto the long side of its triangle. -/
theorem edgeTarget_capBox
    (y : (Canon.mapSpace (shape CobordismLow.Local.pairCorner).toDiagram Y) _⦋0⦌) :
    edgeTarget (NUpleSimplicialSpace.cells 1 Y _⦋1⦌) (capBox y) =
      edgeOf (NUpleSimplicialSpace.cells 1 Y) (capTop y) 0 2 := by
  refine (map_snd_pairValue y (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2))
    (h' := pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide)))).trans
    (Eq.trans ?_ (map_fst_pairValue y (a := 2) (a' := 1) (b := 0) _
      (h' := pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))).symm)
  exact pairValue_congr y (by decide) (by decide)

/-- **Along a seam into a plane a map out of the corner with idle bottom is a universal cap
exactly when its image is one**, the short edge on its top being adjointable there. -/
theorem IsSeam.isUniversalCap_iff (hc : IsSeam c) (hY : IsPlane Y) (hZ : IsPlane Z)
    {y : (Canon.mapSpace (shape CobordismLow.Local.pairCorner).toDiagram Y) _⦋0⦌}
    {x : levelPoint (NUpleSimplicialSpace.cells 1 Y) 0}
    (hbot : SSet.π₀.mk (edgeSource (NUpleSimplicialSpace.cells 1 Y _⦋1⦌) (capBox y)) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x))
    (hadj : IsAdjointable (NUpleSimplicialSpace.cells 1 Z)
      (edgeOf (NUpleSimplicialSpace.cells 1 Z) (mapPoint (cellsMap 1 c) (capTop y)) 0 1)) :
    IsUniversalCap hZ ((Canon.mapSpace.postcomp _ c).app (op ⦋0⦌) y) ↔ IsUniversalCap hY y := by
  refine ⟨fun h => ?_, fun h => h.postcomp c hZ⟩
  obtain ⟨L, P, k, w, a, b, f, g, α, β, φ, hα, hβ, hφ, hL, hk, hw⟩ :=
    exists_pins_of_idle_bottom hY.isSegalSpace_row hY.isSegalSpace_column
      (fun _ => hY.rlp_map_column _ (Function.injective_of_subsingleton (α := Fin 1) _)) hbot
      (edgeTarget_capBox y)
  exact Values.isUnitSquare_of_map (cellsMap 1 c) hY.isSegalSpace_row hY.isSegalSpace_column
    hZ.isSegalSpace_row hZ.isSegalSpace_column (hZ.isCompleteSegalSpace_row _)
    (hZ.isCompleteSegalSpace_row _) (hc.isHomotopyPullback_pinnedMap hY.segal hZ.segal _)
    (fun _ => hZ.rlp_map_column _ (Function.injective_of_subsingleton (α := Fin 1) _))
    h hadj hL hk hw α β φ

end TangleGeneral.Values
