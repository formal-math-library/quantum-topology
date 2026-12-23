import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.TangleGeneral.Values.Proofs.Classes

/-!
# Unit data depend only on their component

Invertibility of a box and universality of a cap depend only on the component of a map, and the
first box of a slab carrying a unit is invertible.  So a component of maps out of the old data is
chosen as soon as one of its maps is unit data, and then all of them are.

## Main results

* `TangleGeneral.Values.IsUnitData.of_π₀_eq`, `mk_mem_unitClasses_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- The first box of a slab carrying a unit is invertible. -/
theorem isIso_first_of_isUnitSlab {W : SimplicialObject (SimplicialObject SSet.{0})}
    {hrows : ∀ a, IsSegalSpace (W.obj a)}
    {hcols : ∀ b, IsSegalSpace (W ⋙ (evaluation _ _).obj b)} {U : ((W _⦋2⦌) _⦋1⦌) _⦋0⦌}
    {z : levelPoint W 3} (h : IsUnitSlab hrows hcols U z) :
    ((HoArrow.ofEdge U).map (W.δ 2)).IsIso := by
  obtain ⟨L, P, k, w, a, b, f, g, i₁₂, i₂₃, φ, adj, -, rfl, hw, -, -, -, hA, -⟩ := h
  let c := (isMarked_pinned hrows hcols).isPinned.face _ (IsPinned.levelMap_δ_two P 0 1 2)
    (IsPinned.levelMap_δ_two L 0 1 3) w
  have : IsIso c := hA
  have hc : (pinnedImage c).IsIso :=
    ⟨⟨_, (isComposite_pinnedImage_inv c).1⟩, ⟨_, (isComposite_pinnedImage_inv c).2⟩⟩
  rw [pinnedImage_face hrows hcols, pinnedImage, hw, HoArrow.map_ofEdge] at hc
  exact hc

variable {Y : Local.Diagram 2} {hY : IsPlane Y}
  {o o' : (mapSpace (shape CobordismLow.Local.pairOld).toDiagram Y) _⦋0⦌}

/-- The first regular box of unit data is invertible. -/
theorem IsUnitData.isIso_leftBox (h : IsUnitData hY o) : (leftBox o).IsIso :=
  lowerSlab_left o ▸ isIso_first_of_isUnitSlab h.1

/-- Invertibility of the value at a box depends only on the component of a map. -/
theorem isIso_pairValue_of_π₀_eq (hY : IsPlane Y) {s : Faces CobordismLow.Local.pairIndex}
    {y y' : (mapSpace (shape s).toDiagram Y) _⦋0⦌} (e : SSet.π₀.mk y = SSet.π₀.mk y')
    {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} {hm}
    (h : (HoArrow.ofEdge (pairValue y α β hm)).IsIso) :
    (HoArrow.ofEdge (pairValue y' α β hm)).IsIso := by
  rw [HoArrow.isIso_ofEdge_iff] at h ⊢
  refine (isInvertible_congr_of_π₀_mk_eq (hY.isSegalSpace_row (op ⦋1⦌)).1 ?_).1 h
  have := congrArg (SSet.mapπ₀ (faceEval (Y := Y) (pairMap α β) hm)) e
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
  exact ((congrArg SSet.π₀.mk (faceEval_app_zero (pairMap α β) hm y)).symm.trans this).trans
    (congrArg SSet.π₀.mk (faceEval_app_zero (pairMap α β) hm y'))

/-- **Unit data depend only on the component.** -/
theorem IsUnitData.of_π₀_eq (h : IsUnitData hY o) (e : SSet.π₀.mk o = SSet.π₀.mk o') :
    IsUnitData hY o' := by
  refine .of_corner (isIso_pairValue_of_π₀_eq hY e h.isIso_leftBox)
    (isIso_pairValue_of_π₀_eq hY e h.2) (h.corner.of_π₀_eq ?_)
  rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, e]

/-- A component of old data is chosen exactly when any of its maps is unit data. -/
theorem mk_mem_unitClasses_iff : SSet.π₀.mk o ∈ unitClasses hY ↔ IsUnitData hY o :=
  ⟨fun ⟨_, e, h⟩ ↦ h.of_π₀_eq e, fun h ↦ ⟨o, rfl, h⟩⟩

end TangleGeneral.Values
