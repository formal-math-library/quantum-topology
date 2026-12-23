import Canon.TangleGeneral.Higher.Proofs.LaterSteps
import Canon.TangleGeneral.Higher.Proofs.Pairs.Births

/-!
# The old data of the later steps are members of exchanges

In a step after the first, the old data of a configuration at a parameter have regular boxes
without critical points, so these are degenerate in the plane.  When moreover their corner is
joined to one which every map to a solid makes a universal cap, they are members of an exchange.

## Main results

* `TangleGeneral.Higher.pairValue_member_of_le`: the values of members over any faces.
* `TangleGeneral.Higher.exists_isExchangeMember_of_degenerate`, `exists_isExchangeMember`,
  `exists_isExchangeMember_dimensionTwo`: **members of exchanges.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat.Bridge
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart (cellIndex pairFace_mem pairFace_mem_old)
open CobordismLow.Local (pairIndex pairRegion pairOld)
open CobordismGeneral.Generation (cubePairIndex cubeOld cubeFaces)
open TangleGeneral.Values (Faces shape shapeMap plane planeIndex solid solidIndex edgePlane IsSolid
  cubeReading cubeFaces_pairOld_le prefixFace prefixFace_mem_cubeFaces pairMap pairValue
  IsDegenerateBox)
open CobordismGeneral.Values (consIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

/-- The values of a member read in the plane, over faces which contain the cube times the shape. -/
theorem pairValue_member_of_le {j : ℕ} {Y : Local.Diagram (j + 2)} {S : SSet.{0}}
    {s : Faces pairIndex} {T : Faces (cubePairIndex j)} (hT : cubeFaces j s ≤ T)
    (C : (shape T).toDiagram ⋙ tensorRight S ⟶ Y) (a : S _⦋0⦌)
    {w : (shape s).toDiagram ⟶ plane j Y}
    (hw : mapSpace.ofHom w = (cubeReading j hT Y).app (op ⦋0⦌)
      (mapSpace.ofHom (Local.insertAt _ a ≫ C)))
    {b d : ℕ} (α : ⦋b⦌ ⟶ ⦋3⦌) (β : ⦋d⦌ ⟶ ⦋2⦌) (h) :
    pairValue (mapSpace.ofHom w) α β h = (C.app _).app (op ⦋0⦌)
      (⟨prefixFace j (pairMap α β), hT (prefixFace_mem_cubeFaces j (f := pairMap α β) h)⟩, a) := by
  rw [hw, cubeReading, NatTrans.comp_app_apply]
  refine (Values.faceValue_cubeShapeMaps j s _ _ (pairMap α β) h).trans ?_
  rw [Canon.mapSpace.precomp_ofHom]
  exact congrArg (fun b ↦ (C.app _).app (op ⦋0⦌)
    (⟨prefixFace j (pairMap α β), hT (prefixFace_mem_cubeFaces j (f := pairMap α β) h)⟩, b))
    (Values.map_const_self a)

section Generic

variable {j : ℕ} {X Z : Local.Diagram (j + 3)} {S : SSet.{0}}

/-- **The old data at a parameter form a member of an exchange** when the two regular boxes have
values in a set `R` of which every box is degenerate and the corner is joined to one which every
map makes a universal cap. -/
theorem exists_isExchangeMember_of_degenerate
    (R : Set ((X.obj (op ((planeIndex (j + 1)).obj (cellIndex 1 1)))) _⦋0⦌))
    (hR : ∀ {s : Faces pairIndex} (v : (shape s).toDiagram ⟶ plane (j + 1) X) {α : ⦋1⦌ ⟶ ⦋3⦌}
      {β : ⦋1⦌ ⟶ ⦋2⦌} {h}, pairValue (mapSpace.ofHom v) α β h ∈ R → IsDegenerateBox v α β h)
    (hZ : IsSolid (solid j Z))
    (C : (shape (cubeOld (j + 1))).toDiagram ⋙ tensorRight S ⟶ X) (a : S _⦋0⦌)
    (hreg : ∀ {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌}
      (h : Values.labelledFace (pairMap α β) ∈ pairOld),
      CobordismGeneral.Generation.IsRegularBoxFace (Values.labelledFace (pairMap α β)) →
      (C.app (op ((planeIndex (j + 1)).obj (cellIndex 1 1)))).app (op ⦋0⦌)
          (⟨prefixFace (j + 1) (pairMap α β),
            cubeFaces_pairOld_le _ (prefixFace_mem_cubeFaces (j + 1) h)⟩, a) ∈ R)
    (c : (shape CobordismLow.Local.pairCorner).toDiagram ⟶ edgePlane (solid j X))
    (hc : ∀ w : (shape pairOld).toDiagram ⟶ plane (j + 1) X,
      mapSpace.ofHom w = (cubeReading (j + 1) (cubeFaces_pairOld_le _) X).app (op ⦋0⦌)
        (mapSpace.ofHom (Local.insertAt _ a ≫ C)) →
      SSet.π₀.mk (mapSpace.ofHom (c ≫ eqToHom (Values.edgePlane_solid j X))) =
        SSet.π₀.mk (mapSpace.ofHom (shapeMap CobordismLow.Local.pairCorner_le_old ≫ w)))
    (hcap : ∀ φ : X ⟶ Z, SSet.π₀.mk (mapSpace.ofHom (c ≫
      Functor.whiskerLeft (consIndex (.mk 1) 2 ⋙ solidIndex j).op φ)) ∈
        Values.capClasses hZ.isPlane_edgePlane) :
    ∃ u : (shape (cubeOld (j + 1))).toDiagram ⟶ X,
      mapSpace.ofHom u = (Local.member _ X S).app (op ⦋0⦌) (a, mapSpace.ofHom C) ∧
      IsExchangeMember hZ u := by
  refine ⟨Local.insertAt _ a ≫ C, ?_, ?_⟩
  · rw [Values.member_app_vertex, Canon.mapSpace.precomp_ofHom]
  obtain ⟨w, hw⟩ := Canon.mapSpace.ofHom_surjective
    ((cubeReading (j + 1) (cubeFaces_pairOld_le _) X).app (op ⦋0⦌)
      (mapSpace.ofHom (Local.insertAt _ a ≫ C)))
  refine ⟨w, c, hw, ?_, ?_, hc w hw, hcap⟩
  · exact hR w ((pairValue_member_of_le _ C a hw _ _ _).symm ▸ hreg
      (pairFace_mem_old (pairFace_mem (α := SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
        (β := SimplexCategory.δ (2 : Fin 3)) (by decide) (by decide)) (by decide) (by decide)
        (by decide))
      (Or.inl (Values.labelledFace_pairMap_le
        (fun x ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, by fin_cases x <;> rfl⟩)
        (fun x ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, by fin_cases x <;> rfl⟩) rfl)))
  · exact hR w ((pairValue_member_of_le _ C a hw _ _ _).symm ▸ hreg
      (pairFace_mem_old (pairFace_mem (α := SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
        (β := SimplexCategory.δ (0 : Fin 3)) (by decide) (by decide)) (by decide) (by decide)
        (by decide))
      (Or.inr (Values.labelledFace_pairMap_le
        (fun x ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, by fin_cases x <;> rfl⟩)
        (fun x ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, by fin_cases x <;> rfl⟩) rfl)))

end Generic

/-- **Members of exchanges among tangles of dimension two**: the two regular boxes have no
critical points and the corner is joined to one which every map makes a universal cap. -/
theorem exists_isExchangeMember_dimensionTwo {k : ℕ} {X Z : Local.Diagram (k + 3)} {S : SSet.{0}}
    (i : (Continuous.markedSub (filtrationCondition (k + 1) 1 0)
      (Labels.baseMap 0 (k + 1) 2)).toDiagram ⟶ X)
    (hZ : IsSolid (solid k Z)) (C : (shape (cubeOld (k + 1))).toDiagram ⋙ tensorRight S ⟶ X)
    (a : S _⦋0⦌)
    (hreg : ∀ {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌}
      (h : Values.labelledFace (pairMap α β) ∈ pairOld),
      CobordismGeneral.Generation.IsRegularBoxFace (Values.labelledFace (pairMap α β)) →
      ∃ r, (C.app (op ((planeIndex (k + 1)).obj (cellIndex 1 1)))).app (op ⦋0⦌)
          (⟨prefixFace (k + 1) (pairMap α β),
            cubeFaces_pairOld_le _ (prefixFace_mem_cubeFaces (k + 1) h)⟩, a) =
        (i.app _).app (op ⦋0⦌) r)
    (c : (shape CobordismLow.Local.pairCorner).toDiagram ⟶ edgePlane (solid k X))
    (hc : ∀ w : (shape pairOld).toDiagram ⟶ plane (k + 1) X,
      mapSpace.ofHom w = (cubeReading (k + 1) (cubeFaces_pairOld_le _) X).app (op ⦋0⦌)
        (mapSpace.ofHom (Local.insertAt _ a ≫ C)) →
      SSet.π₀.mk (mapSpace.ofHom (c ≫ eqToHom (Values.edgePlane_solid k X))) =
        SSet.π₀.mk (mapSpace.ofHom (shapeMap CobordismLow.Local.pairCorner_le_old ≫ w)))
    (hcap : ∀ φ : X ⟶ Z, SSet.π₀.mk (mapSpace.ofHom (c ≫
      Functor.whiskerLeft (consIndex (.mk 1) 2 ⋙ solidIndex k).op φ)) ∈
        Values.capClasses hZ.isPlane_edgePlane) :
    ∃ u : (shape (cubeOld (k + 1))).toDiagram ⟶ X,
      mapSpace.ofHom u = (Local.member _ X S).app (op ⦋0⦌) (a, mapSpace.ofHom C) ∧
      IsExchangeMember hZ u :=
  exists_isExchangeMember_of_degenerate {z | ∃ r, z = (i.app _).app (op ⦋0⦌) r}
    (fun v _ _ _ ⟨r, hr⟩ ↦ isDegenerateBox_of_regularMarked (k := k + 1) (n := 0) i v r hr)
    hZ C a hreg c hc hcap

variable {k n : ℕ} {X Z : Local.Diagram (k + n + 3)} {S : SSet.{0}}
  (i : (Continuous.markedSub (filtrationCondition k (n + 1 + 1) 0)
    (Labels.baseMap 0 k (n + 1 + 1 + 1))).toDiagram ⟶ X)

/-- **The old data at a parameter form a member of an exchange**: the two regular boxes have no
critical points and the corner is joined to one which every map makes a universal cap. -/
theorem exists_isExchangeMember (hZ : IsSolid (solid (k + n) Z))
    (C : (shape (cubeOld (k + n + 1))).toDiagram ⋙ tensorRight S ⟶ X) (a : S _⦋0⦌)
    (hreg : ∀ {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌}
      (h : Values.labelledFace (pairMap α β) ∈ pairOld),
      CobordismGeneral.Generation.IsRegularBoxFace (Values.labelledFace (pairMap α β)) →
      ∃ r, (C.app (op ((planeIndex (k + n + 1)).obj (cellIndex 1 1)))).app (op ⦋0⦌)
          (⟨prefixFace (k + n + 1) (pairMap α β),
            cubeFaces_pairOld_le _ (prefixFace_mem_cubeFaces (k + n + 1) h)⟩, a) =
        (i.app _).app (op ⦋0⦌) r)
    (c : (shape CobordismLow.Local.pairCorner).toDiagram ⟶ edgePlane (solid (k + n) X))
    (hc : ∀ w : (shape pairOld).toDiagram ⟶ plane (k + n + 1) X,
      mapSpace.ofHom w = (cubeReading (k + n + 1) (cubeFaces_pairOld_le _) X).app (op ⦋0⦌)
        (mapSpace.ofHom (Local.insertAt _ a ≫ C)) →
      SSet.π₀.mk (mapSpace.ofHom (c ≫ eqToHom (Values.edgePlane_solid (k + n) X))) =
        SSet.π₀.mk (mapSpace.ofHom (shapeMap CobordismLow.Local.pairCorner_le_old ≫ w)))
    (hcap : ∀ φ : X ⟶ Z, SSet.π₀.mk (mapSpace.ofHom (c ≫
      Functor.whiskerLeft (consIndex (.mk 1) 2 ⋙ solidIndex (k + n)).op φ)) ∈
        Values.capClasses hZ.isPlane_edgePlane) :
    ∃ u : (shape (cubeOld (k + n + 1))).toDiagram ⟶ X,
      mapSpace.ofHom u = (Local.member _ X S).app (op ⦋0⦌) (a, mapSpace.ofHom C) ∧
      IsExchangeMember hZ u :=
  exists_isExchangeMember_of_degenerate (j := k + n) {z | ∃ r, z = (i.app _).app (op ⦋0⦌) r}
    (fun v _ _ _ ⟨r, hr⟩ ↦ isDegenerateBox_of_regularMarked (k := k) (n := n + 1) i v r hr)
    hZ C a hreg c hc hcap

end TangleGeneral.Higher
