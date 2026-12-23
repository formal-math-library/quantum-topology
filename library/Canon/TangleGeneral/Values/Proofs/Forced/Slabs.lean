import Canon.CobordismGeneral.Values.Proofs.Forced.MirroredRegion
import Canon.TangleGeneral.Values.Proofs.Classes

/-!
# The slabs of two mirrored configurations, without labels

A map out of the configuration of a pair, or out of the mirrored one, into a diagram in two
directions has two slabs over its middle level.  When the regular boxes and the long box are
invertible and the outer edges idle, the slabs have invertible outer boxes and composite and idle
edges: the hypotheses of forcing in the cells of the target.

## Main definitions

* `TangleGeneral.Values.oldData`, `upperSlab`, `mirroredLowerSlab`, `mirroredUpperSlab`,
  `mirroredMiddle`: the parts of the two configurations.
* `TangleGeneral.Values.IsZigzag`, `IsMirroredZigzag`: invertible boxes and idle edges.

## Main results

* `TangleGeneral.Values.IsZigzag.slabs`, `IsMirroredZigzag.slabs`: the hypotheses of forcing.
-/

open CategoryTheory Simplicial Opposite HigherCat.Bridge
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo (DualPart.pairFace)
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (mirrorRegion pairFace_mem_mirror)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {Y : Local.Diagram 2}

/-- An edge of the cells in the component of a degenerate one. -/
def IsIdleEdge (e : levelPoint (NUpleSimplicialSpace.cells 1 Y) 1) : Prop :=
  ∃ x : levelPoint (NUpleSimplicialSpace.cells 1 Y) 0,
    SSet.π₀.mk e = SSet.π₀.mk (Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) x)

/-- A box of a map out of a shape is invertible. -/
abbrev IsInvertibleBox {s : Faces CobordismLow.Local.pairIndex}
    (y : (mapSpace (shape s).toDiagram Y) _⦋0⦌) (α : ⦋1⦌ ⟶ ⦋3⦌) (β : ⦋1⦌ ⟶ ⦋2⦌)
    (h : CobordismLow.Local.face (d := CobordismLow.Local.Index.mk 1 (cellIndex 1 1))
      (DualPart.pairFace α β) ∈ s) : Prop :=
  (HoArrow.ofEdge (pairValue y α β h)).IsIso

section Shared

variable {s : Faces CobordismLow.Local.pairIndex} (y : (mapSpace (shape s).toDiagram Y) _⦋0⦌)

/-- A triangle of the middle level is the value there. -/
theorem triangleOf_pairValue {i₀ i₁ i₂ : Fin 4} (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) {hm} {hm'} :
    triangleOf (NUpleSimplicialSpace.cells 1 Y)
        (pairValue y (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) hm) i₀ i₁ i₂ =
      pairValue y (SimplexCategory.mkOfLeComp (n := 3) i₀ i₁ i₂ h₀₁ h₁₂)
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) hm' := by
  have e : SimplexCategory.mkOfLeComp i₀ (i₀ ⊔ i₁) (i₀ ⊔ i₁ ⊔ i₂) le_sup_left le_sup_left ≫
      𝟙 ⦋3⦌ = SimplexCategory.mkOfLeComp (n := 3) i₀ i₁ i₂ h₀₁ h₁₂ := by
    rw [Category.comp_id]
    simp [sup_of_le_right h₀₁, sup_of_le_right h₁₂]
  exact (map_fst_pairValue y _ (h' := e.symm ▸ hm')).trans (pairValue_congr y e rfl)

/-- A side of a slab is a box. -/
theorem map_ofEdge_pairValue {α : ⦋2⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} (θ : ⦋1⦌ ⟶ ⦋2⦌)
    {γ : ⦋1⦌ ⟶ ⦋3⦌} {hm} {hm'} (e : θ ≫ α = γ) :
    (HoArrow.ofEdge (pairValue y α β hm)).map ((NUpleSimplicialSpace.cells 1 Y).map θ.op) =
      HoArrow.ofEdge (pairValue y γ β hm') := by
  subst e
  exact (HoArrow.map_ofEdge _ _).trans (congrArg HoArrow.ofEdge (map_fst_pairValue y θ))

/-- Two stacked boxes compose to the long one. -/
theorem isComposite_pairValue {γ : ⦋1⦌ ⟶ ⦋3⦌}
    (hm : CobordismLow.Local.face (d := CobordismLow.Local.Index.mk 1 (cellIndex 1 2))
      (DualPart.pairFace γ (𝟙 ⦋2⦌)) ∈ s) {h₂ h₀ h₁} :
    HoArrow.IsComposite (HoArrow.ofEdge (pairValue y γ (SimplexCategory.δ (2 : Fin 3)) h₂))
      (HoArrow.ofEdge (pairValue y γ (SimplexCategory.δ (0 : Fin 3)) h₀))
      (HoArrow.ofEdge (pairValue y γ (SimplexCategory.δ (1 : Fin 3)) h₁)) := by
  have part : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) {h}, HoArrow.ofEdge
      ((((NUpleSimplicialSpace.cells 1 Y) _⦋1⦌).map θ.op).app (op ⦋0⦌)
        (pairValue y γ (𝟙 ⦋2⦌) hm)) = HoArrow.ofEdge (pairValue y γ θ h) :=
    fun θ {h} ↦ congrArg HoArrow.ofEdge ((map_snd_pairValue y θ
      (h' := (Category.comp_id θ).symm ▸ h)).trans
        (pairValue_congr y rfl (Category.comp_id θ)))
  rw [← part (SimplexCategory.δ (2 : Fin 3)), ← part (SimplexCategory.δ (0 : Fin 3)),
    ← part (SimplexCategory.δ (1 : Fin 3))]
  exact HoArrow.isComposite_of_triangle _

/-- The outer edge of a slab is the value on an edge of the bottom or of the top. -/
theorem edgeOf_row_pairValue {α : ⦋2⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} {e : Fin 2} {i j : Fin 3}
    {γ : ⦋1⦌ ⟶ ⦋3⦌} {c : Fin 3} {hm} {hm'}
    (hrow : CobordismLow.Local.face (d := CobordismLow.Local.Index.mk 1 (cellIndex 2 0))
      (DualPart.pairFace α (SimplexCategory.const ⦋0⦌ ⦋2⦌ c)) ∈ s)
    (eγ : SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left ≫ α = γ) (ec : β.toOrderHom e = c) :
    edgeOf (NUpleSimplicialSpace.cells 1 Y) ((((NUpleSimplicialSpace.cells 1 Y) _⦋2⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op).app (op ⦋0⦌) (pairValue y α β hm)) i j =
      pairValue y γ (SimplexCategory.const ⦋0⦌ ⦋2⦌ c) hm' := by
  subst eγ ec
  refine (congrArg (Bridge.levelMap _) ((map_snd_pairValue y _
    (h' := (SimplexCategory.const_comp _ β e).symm ▸ hrow)).trans
      (pairValue_congr y (h' := hrow) rfl (SimplexCategory.const_comp _ β e)))).trans ?_
  exact map_fst_pairValue y _

end Shared

section Zigzag

variable (y : (mapSpace (shape CobordismLow.Local.pairRegion).toDiagram Y) _⦋0⦌)

/-- The old data of a map out of the configuration. -/
abbrev oldData : (mapSpace (shape CobordismLow.Local.pairOld).toDiagram Y) _⦋0⦌ :=
  (mapSpace.precomp (shapeMap (CobordismLow.Local.pairOld_le.trans
    CobordismLow.Local.pairCell_le)) Y).app (op ⦋0⦌) y

/-- The upper slab of a map out of the configuration. -/
def upperSlab : (((NUpleSimplicialSpace.cells 1 Y) _⦋2⦌) _⦋1⦌) _⦋0⦌ :=
  pairValue y (SimplexCategory.mkOfLeComp (n := 3) 0 2 3 (by decide) (by decide))
    (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide))

/-- A zigzag: invertible regular boxes and long box, idle bottom of the lower right and idle top
of the upper left box. -/
structure IsZigzag : Prop where
  /-- The lower left box. -/
  left : IsInvertibleBox y (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
    (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem (by decide) (by decide))
  /-- The upper right box. -/
  right : IsInvertibleBox y (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
    (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide))
  /-- The long box. -/
  long : IsInvertibleBox y (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
    (SimplexCategory.δ (1 : Fin 3)) (pairFace_mem (by decide) (by decide))
  /-- The bottom of the lower right box. -/
  bottom : IsIdleEdge (pairValue y (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem (by decide) (by decide)))
  /-- The top of the upper left box. -/
  top : IsIdleEdge (pairValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pairFace_mem (by decide) (by decide)))

variable {y}

/-- **The slabs of a zigzag.** -/
theorem IsZigzag.slabs (h : IsZigzag y) :
    ((((NUpleSimplicialSpace.cells 1 Y) _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app
        (op ⦋0⦌) (lowerSlab (oldData y)) =
      triangleOf (NUpleSimplicialSpace.cells 1 Y) (middleLevel (oldData y)) 0 1 3) ∧
    ((((NUpleSimplicialSpace.cells 1 Y) _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app
        (op ⦋0⦌) (upperSlab y) =
      triangleOf (NUpleSimplicialSpace.cells 1 Y) (middleLevel (oldData y)) 0 2 3) ∧
    IsIdleEdge (edgeOf (NUpleSimplicialSpace.cells 1 Y)
      ((((NUpleSimplicialSpace.cells 1 Y) _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app
        (op ⦋0⦌) (lowerSlab (oldData y))) 1 2) ∧
    IsIdleEdge (edgeOf (NUpleSimplicialSpace.cells 1 Y)
      ((((NUpleSimplicialSpace.cells 1 Y) _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app
        (op ⦋0⦌) (upperSlab y)) 0 1) ∧
    ((HoArrow.ofEdge (lowerSlab (oldData y))).map ((NUpleSimplicialSpace.cells 1 Y).δ 2)).IsIso ∧
    ((HoArrow.ofEdge (upperSlab y)).map ((NUpleSimplicialSpace.cells 1 Y).δ 0)).IsIso ∧
    ∃ r : HoArrow ((NUpleSimplicialSpace.cells 1 Y) _⦋1⦌),
      HoArrow.IsComposite
        ((HoArrow.ofEdge (lowerSlab (oldData y))).map ((NUpleSimplicialSpace.cells 1 Y).δ 1))
        ((HoArrow.ofEdge (upperSlab y)).map ((NUpleSimplicialSpace.cells 1 Y).δ 1)) r ∧
      r.IsIso := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, _, ?_, h.long⟩
  · exact ((map_snd_pairValue y _ (h' := pairFace_mem (by decide) (by decide))).trans
      (pairValue_congr y (h' := pairFace_mem (by decide) (by decide)) rfl
        (SimplexCategory.const_comp _ _ _))).trans
      (triangleOf_pairValue y (i₀ := 0) (i₁ := 1) (i₂ := 3) (by decide) (by decide)
        (hm' := pairFace_mem (by decide) (by decide))).symm
  · exact ((map_snd_pairValue y _ (h' := pairFace_mem (by decide) (by decide))).trans
      (pairValue_congr y (h' := pairFace_mem (by decide) (by decide)) rfl
        (SimplexCategory.const_comp _ _ _))).trans
      (triangleOf_pairValue y (i₀ := 0) (i₁ := 2) (i₂ := 3) (by decide) (by decide)
        (hm' := pairFace_mem (by decide) (by decide))).symm
  · refine Eq.mpr (congrArg IsIdleEdge (edgeOf_row_pairValue y ?_ ?_ rfl)) h.bottom
    exacts [pairFace_mem (by decide) (by decide), by decide]
  · refine Eq.mpr (congrArg IsIdleEdge (edgeOf_row_pairValue y ?_ ?_ rfl)) h.top
    exacts [pairFace_mem (by decide) (by decide), by decide]
  · refine Eq.mpr (congrArg HoArrow.IsIso
      (map_ofEdge_pairValue y (SimplexCategory.δ (2 : Fin 3)) ?_)) h.left
    decide
  · refine Eq.mpr (congrArg HoArrow.IsIso
      (map_ofEdge_pairValue y (SimplexCategory.δ (0 : Fin 3)) ?_)) h.right
    decide
  · rw [show (HoArrow.ofEdge (lowerSlab (oldData y))).map ((NUpleSimplicialSpace.cells 1 Y).δ 1) =
        _ from map_ofEdge_pairValue y (SimplexCategory.δ (1 : Fin 3))
          (γ := SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
          (hm' := pairFace_mem (by decide) (by decide)) (by decide),
      show (HoArrow.ofEdge (upperSlab y)).map ((NUpleSimplicialSpace.cells 1 Y).δ 1) = _ from
        map_ofEdge_pairValue y (SimplexCategory.δ (1 : Fin 3))
          (γ := SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
          (hm' := pairFace_mem (by decide) (by decide)) (by decide)]
    exact isComposite_pairValue y (pairFace_mem (by decide) (by decide))

end Zigzag

section Mirrored

variable (y : (mapSpace (shape mirrorRegion).toDiagram Y) _⦋0⦌)

/-- The lower slab of a map out of the mirrored configuration. -/
def mirroredLowerSlab : (((NUpleSimplicialSpace.cells 1 Y) _⦋2⦌) _⦋1⦌) _⦋0⦌ :=
  pairValue y (SimplexCategory.mkOfLeComp (n := 3) 0 2 3 (by decide) (by decide))
    (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide))

/-- The upper slab of a map out of the mirrored configuration. -/
def mirroredUpperSlab : (((NUpleSimplicialSpace.cells 1 Y) _⦋2⦌) _⦋1⦌) _⦋0⦌ :=
  pairValue y (SimplexCategory.mkOfLeComp (n := 3) 0 1 3 (by decide) (by decide))
    (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide))

/-- The middle level of a map out of the mirrored configuration. -/
def mirroredMiddle : levelPoint (NUpleSimplicialSpace.cells 1 Y) 3 :=
  pairValue y (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
    (pairFace_mem_mirror (by decide) (by decide))

/-- A mirrored zigzag: invertible regular boxes and long box, idle bottom of the lower left and
idle top of the upper right box. -/
structure IsMirroredZigzag : Prop where
  /-- The lower right box. -/
  right : IsInvertibleBox y (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
    (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide))
  /-- The upper left box. -/
  left : IsInvertibleBox y (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
    (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide))
  /-- The long box. -/
  long : IsInvertibleBox y (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
    (SimplexCategory.δ (1 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide))
  /-- The bottom of the lower left box. -/
  bottom : IsIdleEdge (pairValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem_mirror (by decide) (by decide)))
  /-- The top of the upper right box. -/
  top : IsIdleEdge (pairValue y (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pairFace_mem_mirror (by decide) (by decide)))

variable {y}

/-- **The slabs of a mirrored zigzag.** -/
theorem IsMirroredZigzag.slabs (h : IsMirroredZigzag y) :
    ((((NUpleSimplicialSpace.cells 1 Y) _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app
        (op ⦋0⦌) (mirroredLowerSlab y) =
      triangleOf (NUpleSimplicialSpace.cells 1 Y) (mirroredMiddle y) 0 2 3) ∧
    ((((NUpleSimplicialSpace.cells 1 Y) _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app
        (op ⦋0⦌) (mirroredUpperSlab y) =
      triangleOf (NUpleSimplicialSpace.cells 1 Y) (mirroredMiddle y) 0 1 3) ∧
    IsIdleEdge (edgeOf (NUpleSimplicialSpace.cells 1 Y)
      ((((NUpleSimplicialSpace.cells 1 Y) _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app
        (op ⦋0⦌) (mirroredLowerSlab y)) 0 1) ∧
    IsIdleEdge (edgeOf (NUpleSimplicialSpace.cells 1 Y)
      ((((NUpleSimplicialSpace.cells 1 Y) _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app
        (op ⦋0⦌) (mirroredUpperSlab y)) 1 2) ∧
    ((HoArrow.ofEdge (mirroredLowerSlab y)).map ((NUpleSimplicialSpace.cells 1 Y).δ 0)).IsIso ∧
    ((HoArrow.ofEdge (mirroredUpperSlab y)).map ((NUpleSimplicialSpace.cells 1 Y).δ 2)).IsIso ∧
    ∃ r : HoArrow ((NUpleSimplicialSpace.cells 1 Y) _⦋1⦌),
      HoArrow.IsComposite
        ((HoArrow.ofEdge (mirroredLowerSlab y)).map ((NUpleSimplicialSpace.cells 1 Y).δ 1))
        ((HoArrow.ofEdge (mirroredUpperSlab y)).map ((NUpleSimplicialSpace.cells 1 Y).δ 1)) r ∧
      r.IsIso := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, _, ?_, h.long⟩
  · exact ((map_snd_pairValue y _ (h' := pairFace_mem_mirror (by decide) (by decide))).trans
      (pairValue_congr y (h' := pairFace_mem_mirror (by decide) (by decide)) rfl
        (SimplexCategory.const_comp _ _ _))).trans
      (triangleOf_pairValue y (i₀ := 0) (i₁ := 2) (i₂ := 3) (by decide) (by decide)
        (hm' := pairFace_mem_mirror (by decide) (by decide))).symm
  · exact ((map_snd_pairValue y _ (h' := pairFace_mem_mirror (by decide) (by decide))).trans
      (pairValue_congr y (h' := pairFace_mem_mirror (by decide) (by decide)) rfl
        (SimplexCategory.const_comp _ _ _))).trans
      (triangleOf_pairValue y (i₀ := 0) (i₁ := 1) (i₂ := 3) (by decide) (by decide)
        (hm' := pairFace_mem_mirror (by decide) (by decide))).symm
  · refine Eq.mpr (congrArg IsIdleEdge (edgeOf_row_pairValue y ?_ ?_ rfl)) h.bottom
    exacts [pairFace_mem_mirror (by decide) (by decide), by decide]
  · refine Eq.mpr (congrArg IsIdleEdge (edgeOf_row_pairValue y ?_ ?_ rfl)) h.top
    exacts [pairFace_mem_mirror (by decide) (by decide), by decide]
  · refine Eq.mpr (congrArg HoArrow.IsIso
      (map_ofEdge_pairValue y (SimplexCategory.δ (0 : Fin 3)) ?_)) h.right
    decide
  · refine Eq.mpr (congrArg HoArrow.IsIso
      (map_ofEdge_pairValue y (SimplexCategory.δ (2 : Fin 3)) ?_)) h.left
    decide
  · rw [show (HoArrow.ofEdge (mirroredLowerSlab y)).map ((NUpleSimplicialSpace.cells 1 Y).δ 1) = _
        from map_ofEdge_pairValue y (SimplexCategory.δ (1 : Fin 3))
          (γ := SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
          (hm' := pairFace_mem_mirror (by decide) (by decide)) (by decide),
      show (HoArrow.ofEdge (mirroredUpperSlab y)).map ((NUpleSimplicialSpace.cells 1 Y).δ 1) = _
        from map_ofEdge_pairValue y (SimplexCategory.δ (1 : Fin 3))
          (γ := SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
          (hm' := pairFace_mem_mirror (by decide) (by decide)) (by decide)]
    exact isComposite_pairValue y (pairFace_mem_mirror (by decide) (by decide))

end Mirrored


end TangleGeneral.Values

end
