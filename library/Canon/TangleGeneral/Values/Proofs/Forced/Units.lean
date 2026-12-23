import Canon.TangleGeneral.Values.Proofs.Forced.MirroredShape
import Canon.TangleGeneral.Values.Proofs.Forced.Slabs

/-!
# Two mirrored zigzags force a unit in a plane

A zigzag gives an invertible triangle composite on the side of the second short edge of its
corner, a mirrored zigzag with the same corner up to paths one on the side of the first.  So in a
plane, whose first direction need not be complete, the corner is a universal cap and the old data
of the zigzag are unit data as soon as the edges are adjointable.

## Main definitions

* `TangleGeneral.Values.IsSurjectiveCap`: a surjective cap on a map out of the corner.

## Main results

* `TangleGeneral.Values.IsMirroredZigzag.isSurjectiveCap`
* `TangleGeneral.Values.forced`: **forcing by two mirrored zigzags.**
* `TangleGeneral.Values.forced_mem_classes`: the same for the chosen components.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo (DualPart.pairFace)
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (mirrorRegion pairFace_mem_mirror HasSurjectiveCap
  hasSurjectiveCap_of_mirroredSlabs isUnitSlab_of_twoSlabs shiftCuts)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {Y : Local.Diagram 2} (hY : IsPlane Y)

/-- The square and the triangle of a map out of the corner carry a surjective cap. -/
def IsSurjectiveCap (y : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram Y) _⦋0⦌) :
    Prop :=
  HasSurjectiveCap hY.isSegalSpace_row hY.isSegalSpace_column (capBox y) (capTop y)

variable {hY}

/-- **Surjective caps depend only on the component.** -/
theorem IsSurjectiveCap.of_π₀_eq
    {y y' : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram Y) _⦋0⦌}
    (hy : IsSurjectiveCap hY y) (e : SSet.π₀.mk y = SSet.π₀.mk y') : IsSurjectiveCap hY y' := by
  have := Canon.mapSpace.kanComplex hY.fibrant
    (X := (shape CobordismLow.Local.pairCorner).toDiagram)
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq e
  obtain ⟨hU₀, hU₁⟩ := intervalVertex_comp_faceEval γ
    (pairMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.δ (2 : Fin 3)))
    (pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide)))
  obtain ⟨hz₀, hz₁⟩ := intervalVertex_comp_faceEval γ
    (pairMap (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1))
    (pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))
  exact HasSurjectiveCap.of_path hy _ _
    ((Category.assoc _ _ _).trans
      ((congrArg (SSet.yonedaEquiv.symm γ.edge ≫ ·) capBox_target).trans
        (Category.assoc _ _ _).symm))
    hU₀ hU₁ hz₀ hz₁

/-- The values on the corner inside the mirrored configuration. -/
theorem pairValue_shiftedCorner (y : (mapSpace (shape mirrorRegion).toDiagram Y) _⦋0⦌)
    {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) {h} {h'} :
    pairValue ((mapSpace.precomp shiftedCorner Y).app (op ⦋0⦌) y) α β h =
      pairValue y (α ≫ shiftCuts) β h' :=
  congrArg (fun t ↦ (y.app _).app (op ⦋0⦌) (t, mapSpace.idSimplex (op ⦋0⦌)))
    (Subtype.ext (Quiver.Hom.unop_inj (funext fun i ↦ by
      fin_cases i
      · rfl
      · exact Category.comp_id β)))

/-- The first box of the lower slab of a mirrored configuration is the shifted corner. -/
theorem δ_mirroredLowerSlab (y : (mapSpace (shape mirrorRegion).toDiagram Y) _⦋0⦌) :
    (((NUpleSimplicialSpace.cells 1 Y).δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌)
        (mirroredLowerSlab y) =
      capBox ((mapSpace.precomp shiftedCorner Y).app (op ⦋0⦌) y) :=
  ((map_fst_pairValue y (SimplexCategory.δ (2 : Fin 3))
    (h' := pairFace_mem_mirror (by decide) (by decide))).trans
    (pairValue_congr y (by decide) rfl)).trans
      (pairValue_shiftedCorner y _ _ (h' := pairFace_mem_mirror (by decide) (by decide))).symm

/-- The first triangle of the middle level is the top of the shifted corner. -/
theorem triangleOf_mirroredMiddle (y : (mapSpace (shape mirrorRegion).toDiagram Y) _⦋0⦌) :
    triangleOf (NUpleSimplicialSpace.cells 1 Y) (mirroredMiddle y) 0 1 2 =
      capTop ((mapSpace.precomp shiftedCorner Y).app (op ⦋0⦌) y) :=
  ((triangleOf_pairValue y (by decide) (by decide)
    (hm' := pairFace_mem_mirror (by decide) (by decide))).trans
    (pairValue_congr y (by decide) rfl)).trans
      (pairValue_shiftedCorner y _ _ (h' := pairFace_mem_mirror (by decide) (by decide))).symm

/-- The restriction of a map out of the configuration to the corner. -/
abbrev regionCorner (y : (mapSpace (shape CobordismLow.Local.pairRegion).toDiagram Y) _⦋0⦌) :
    (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram Y) _⦋0⦌ :=
  (toCorner Y).app (op ⦋0⦌) (oldData y)

/-- **A mirrored zigzag gives a surjective cap.** -/
theorem IsMirroredZigzag.isSurjectiveCap
    {y : (mapSpace (shape mirrorRegion).toDiagram Y) _⦋0⦌} (h : IsMirroredZigzag y)
    (hY : IsPlane Y) :
    IsSurjectiveCap hY ((mapSpace.precomp shiftedCorner Y).app (op ⦋0⦌) y) := by
  obtain ⟨hU, hV, ⟨_, hb⟩, ⟨_, ht⟩, hA, hB, r, hr, hri⟩ := h.slabs
  have key := hasSurjectiveCap_of_mirroredSlabs hY.isSegalSpace_row hY.isSegalSpace_column
    (fun i ↦ hY.rlp_map_column _ (Function.injective_of_subsingleton (α := Fin 1) _))
    hU hV hb ht hA hB hr hri
  rwa [δ_mirroredLowerSlab, triangleOf_mirroredMiddle] at key

/-- A zigzag whose corner is a surjective cap has unit data, when its left short edge is
adjointable. -/
theorem IsZigzag.isUnitData_of_surjectiveCap
    {y : (mapSpace (shape CobordismLow.Local.pairRegion).toDiagram Y) _⦋0⦌} (h : IsZigzag y)
    (hadj : IsAdjointable (NUpleSimplicialSpace.cells 1 Y)
      (edgeOf (NUpleSimplicialSpace.cells 1 Y) (middleLevel (oldData y)) 1 2))
    (hcap : IsSurjectiveCap hY (regionCorner y)) : IsUnitData hY (oldData y) := by
  obtain ⟨hU, hV, ⟨_, hb⟩, ⟨_, ht⟩, hA, hB, r, hr, hri⟩ := h.slabs
  refine ⟨isUnitSlab_of_twoSlabs _ _
    (fun i ↦ hY.rlp_map_column _ (Function.injective_of_subsingleton (α := Fin 1) _))
    (hY.isCompleteSegalSpace_row (op ⦋1⦌)) (hY.isCompleteSegalSpace_row (op ⦋2⦌))
    hU hV hb ht hA hB hr hri hadj ?_, h.right⟩
  rw [lowerSlab_right, triangleOf_middleLevel]
  exact hcap

/-- **Forcing by two mirrored zigzags.**  In a plane with adjointable edges, two mirrored zigzags
whose corners lie in one component have unit data in the lower boxes and universal caps in the
corners. -/
theorem forced (hY : IsPlane Y)
    (hadj : ∀ q : levelPoint (NUpleSimplicialSpace.cells 1 Y) 1,
      IsAdjointable (NUpleSimplicialSpace.cells 1 Y) q)
    {y : (mapSpace (shape CobordismLow.Local.pairRegion).toDiagram Y) _⦋0⦌} (h : IsZigzag y)
    {y' : (mapSpace (shape mirrorRegion).toDiagram Y) _⦋0⦌} (h' : IsMirroredZigzag y')
    (e : SSet.π₀.mk ((mapSpace.precomp shiftedCorner Y).app (op ⦋0⦌) y') =
      SSet.π₀.mk (regionCorner y)) :
    IsUnitData hY (oldData y) ∧ IsUniversalCap hY (regionCorner y) ∧
      IsUniversalCap hY ((mapSpace.precomp shiftedCorner Y).app (op ⦋0⦌) y') :=
  have hu := h.isUnitData_of_surjectiveCap (hadj _) ((h'.isSurjectiveCap hY).of_π₀_eq e)
  ⟨hu, hu.corner, hu.corner.of_π₀_eq e.symm⟩

/-- **The forced components**: those of the lower boxes and of the corners are chosen. -/
theorem forced_mem_classes (hY : IsPlane Y)
    (hadj : ∀ q : levelPoint (NUpleSimplicialSpace.cells 1 Y) 1,
      IsAdjointable (NUpleSimplicialSpace.cells 1 Y) q)
    {y : (mapSpace (shape CobordismLow.Local.pairRegion).toDiagram Y) _⦋0⦌} (h : IsZigzag y)
    {y' : (mapSpace (shape mirrorRegion).toDiagram Y) _⦋0⦌} (h' : IsMirroredZigzag y')
    (e : SSet.π₀.mk ((mapSpace.precomp shiftedCorner Y).app (op ⦋0⦌) y') =
      SSet.π₀.mk (regionCorner y)) :
    SSet.π₀.mk (oldData y) ∈ unitClasses hY ∧ SSet.π₀.mk (regionCorner y) ∈ capClasses hY :=
  have hu := forced hY hadj h h' e
  ⟨⟨_, rfl, hu.1⟩, ⟨_, rfl, hu.2.1⟩⟩

end TangleGeneral.Values

end
