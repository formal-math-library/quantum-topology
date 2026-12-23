import Canon.Lemmas.HigherCat.CellBoundary
import Canon.TangleGeneral.Values.Proofs.Exports.Boxes

/-!
# The cells of a configuration over a cube

The cube times the upper left box, and times the long box, are read on the cell with one interval
in each direction.  Attaching the cell along its boundary to the old data gives the old data with
either box, and with the upper left box the configuration is generated up to a local map.

## Main definitions

* `TangleGeneral.Higher.upperLeftCell`, `longCell`: the two boxes on the cell.
* `TangleGeneral.Higher.upperLeftSides`, `longSides`: their boundaries in the old data.

## Main results

* `TangleGeneral.Higher.isPushout_upperLeftCell`, `isPushout_longCell`: the attaching squares.
* `TangleGeneral.Higher.isLocal_shapeMap_cubeCell`: the upper left box generates the configuration.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (Face hullBoundary pairIndex pairRegion pairCell pairOld embFace topFace
  avoiding rowVertices triangleVertices upperLeftVertices longVertices)
open CobordismGeneral.Generation (cubeIndex cubePairIndex cubeBox cubeWith cubeWith_mono cubeCell
  cubeLong cubeRegion cubeOld cubeOld_le cubeOld_le_long cubeCell_le prefixIndex prefixVertices)
open TangleGeneral.Values (shape shapeMap faceBox faceBoxBoundary labelledFace Faces)
open TangleGeneral.Local (IsLocal Sub)

noncomputable section

namespace TangleGeneral.Higher

variable {N : ℕ}

/-- A representable diagram as a corepresented one. -/
def representableToCorep (q : Fin N → SimplexCategory) :
    representable.{0} q ⟶ Canon.mapSpace.corep (op q) where
  app _ := { app := fun _ ↦ ↾fun g ↦ g.down.op, naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

instance isIso_representableToCorep (q : Fin N → SimplexCategory) :
    IsIso (representableToCorep q) :=
  ⟨Values.corepToRepresentable q, rfl, rfl⟩

/-- A map into the cube is on the boundary exactly when its face misses an end. -/
theorem mem_hullBoundary_cubeIndex_iff {J : (Fin N → SimplexCategory)ᵒᵖ}
    (g : ULift.{0} (J.unop ⟶ cubeIndex N)) :
    labelledFace g.down.op ∈ hullBoundary 1 (cubeIndex N) ↔
      g ∈ (representableBoundaryPresheaf.{0} (cubeIndex N)).obj J := by
  rw [mem_representableBoundaryPresheaf_iff]
  change ¬(_ ∧ _) ↔ _
  rw [and_iff_left (Values.labelledFace_snd _), not_forall]
  refine exists_congr fun i ↦ not_congr ?_
  change (0 : Fin 2) ∈ Finset.univ.image (fun x ↦ (g.down i).toOrderHom x) ∧
    Fin.last 1 ∈ Finset.univ.image (fun x ↦ (g.down i).toOrderHom x) ↔ _
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun h y ↦ Fin.cases h.1 (fun z ↦ (Fin.eq_zero z).symm ▸ h.2) y, fun h ↦ ⟨h 0, h _⟩⟩

/-- The boundary of the cube, as a shape. -/
def boundaryToShape (N : ℕ) :
    representableBoundary.{0} (cubeIndex N) ⟶ (shape (hullBoundary 1 (cubeIndex N))).toDiagram :=
  Sub.lift (representableBoundaryι _ ≫ representableToCorep _) _ fun z ↦
    (mem_hullBoundary_cubeIndex_iff z.1).2 z.2

instance isIso_boundaryToShape (N : ℕ) : IsIso (boundaryToShape N) :=
  Sub.isIso_lift (representableBoundaryι.{0} (cubeIndex N) ≫ representableToCorep _)
    (shape (hullBoundary 1 (cubeIndex N))) (fun z ↦ (mem_hullBoundary_cubeIndex_iff z.1).2 z.2)
    (fun {_ _} _ _ e ↦ Subtype.ext (ULift.ext _ _ (congrArg Quiver.Hom.unop e)))
    fun {_ _} z hz ↦
      ⟨⟨ULift.up z.unop, (mem_hullBoundary_cubeIndex_iff (ULift.up z.unop)).1 hz⟩, rfl⟩

variable (j : ℕ)

/-- The cube times the upper left box, on the cell. -/
def upperLeftCell : representable.{0} (cubeIndex (j + 2)) ⟶ (shape (cubeCell j)).toDiagram :=
  representableToCorep _ ≫
    faceBox (cubeBox j upperLeftVertices) Values.cubeBox_upperLeft.1

/-- The boundary of the upper left box, in the old data. -/
def upperLeftSides :
    representableBoundary.{0} (cubeIndex (j + 2)) ⟶ (shape (cubeOld j)).toDiagram :=
  boundaryToShape _ ≫ faceBoxBoundary (cubeBox j upperLeftVertices)
    fun G hG ↦ (Values.cubeBox_upperLeft.2.1 G).2 hG

/-- The cube times the long box, on the cell. -/
def longCell : representable.{0} (cubeIndex (j + 2)) ⟶ (shape (cubeLong j)).toDiagram :=
  representableToCorep _ ≫ faceBox (cubeBox j longVertices) Values.cubeBox_long.1

/-- The boundary of the long box, in the old data. -/
def longSides : representableBoundary.{0} (cubeIndex (j + 2)) ⟶ (shape (cubeOld j)).toDiagram :=
  boundaryToShape _ ≫ faceBoxBoundary (cubeBox j longVertices)
    fun G hG ↦ (Values.cubeBox_long.2.1 G).2 hG

/-- **The upper left box attached along the boundary of the cell.** -/
theorem isPushout_upperLeftCell :
    IsPushout (upperLeftSides j) (representableBoundaryι.{0} (cubeIndex (j + 2)))
      (shapeMap (cubeOld_le j)) (upperLeftCell j) :=
  (Values.isPushout_cubeCell j).of_iso (asIso (boundaryToShape _)).symm (Iso.refl _)
    (asIso (representableToCorep _)).symm (Iso.refl _) (by simp [upperLeftSides])
    ((Iso.comp_inv_eq _).2 (by simp; rfl)) (by simp) (by simp [upperLeftCell])

/-- **The long box attached along the boundary of the cell.** -/
theorem isPushout_longCell :
    IsPushout (longSides j) (representableBoundaryι.{0} (cubeIndex (j + 2)))
      (shapeMap (cubeOld_le_long j)) (longCell j) :=
  (Values.isPushout_cubeLong j).of_iso (asIso (boundaryToShape _)).symm (Iso.refl _)
    (asIso (representableToCorep _)).symm (Iso.refl _) (by simp [longSides])
    ((Iso.comp_inv_eq _).2 (by simp; rfl)) (by simp) (by simp [longCell])

/-- Attaching over the cube a box with a long side is local. -/
theorem isLocal_shapeMap_cubeWith {q : Fin 2 → SimplexCategory}
    (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((pairIndex i).len + 1)) {t s s' : Faces pairIndex}
    (hle : s ≤ s') (hs't : s' ≤ t)
    (htop : embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 q) ∈ s')
    (hpull : CobordismLow.Local.pullFaces v (Function.Embedding.refl (Fin 1)) s = hullBoundary 1 q)
    (hcover : ∀ G ∈ s', G ∈ s ∨ G ≤ embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 q))
    (hq : ∃ i, 2 ≤ (q i).len) :
    IsLocal (shapeMap (cubeWith_mono j (t := t) hle)) :=
  have ⟨_, hi⟩ := CobordismGeneral.Generation.exists_le_len_prefixIndex hq j
  Values.isLocal_shapeMap_of_box _ (prefixVertices j v) hi
    (CobordismGeneral.Generation.embFace_prefixVertices_mem v _ hs't htop _)
    (CobordismGeneral.Generation.cubeWith_cover v _ hcover)
    fun G ↦ SetLike.ext_iff.1
      (CobordismGeneral.Generation.pullFaces_cubeWith_eq v _ hs't htop hpull) G

/-- **The configuration is generated by the upper left box**, also over the cube. -/
theorem isLocal_shapeMap_cubeCell : IsLocal (shapeMap (cubeCell_le j)) := by
  let t := pairRegion ⊓
    avoiding (k := pairIndex) ({0, 3} : Finset (Fin 4)) ({0, 2} : Finset (Fin 3))
  have h₁ : pairCell ≤ t := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have h₂ : t ≤ pairRegion := inf_le_left
  have key : ∀ (b : Faces (cubePairIndex j)) (hb : cubeCell j ≤ b),
      b = cubeWith j pairRegion pairRegion → IsLocal (shapeMap hb) := by
    rintro b hb rfl
    rw [show shapeMap hb = shapeMap (cubeWith_mono j h₁) ≫ shapeMap (cubeWith_mono j h₂) from
      (Sub.homOfLE_comp _ _).symm]
    refine IsLocal.comp ?_ ?_
    · have hs : pairCell = t ⊓ avoiding (k := pairIndex) ({0, 3} : Finset (Fin 4))
          ({1, 2} : Finset (Fin 3)) := by simp only [t, pairCell, inf_comm, inf_left_comm]
      have hrow : embFace rowVertices (Function.Embedding.refl (Fin 1))
          (topFace 1 ![⦋2⦌, ⦋1⦌]) ∈ t := by
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> first
          | exact CobordismLow.Local.embFace_mem_avoiding_one _ _ (Finset.mem_insert_self _ _)
              fun y ↦ Fin.succ_ne_zero y
          | exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _)
              fun y ↦ (by decide : ∀ y : Fin 3, (![0, 2, 3] : Fin 3 → Fin 4) y ≠ 1) y
      exact isLocal_shapeMap_cubeWith j rowVertices h₁ h₂ hrow
        (hs ▸ CobordismGeneral.Generation.pullFaces_inf_avoiding hrow rfl rfl)
        (fun G hG ↦ hs ▸ CobordismGeneral.Generation.mem_inf_avoiding_or_le (s' := t)
          (v := rowVertices) (fun G hG hl ha hb ↦
          (by decide : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)),
            {0, 3} ⊆ A → {1, 2} ⊆ B → ¬({1} ⊆ A ∧ {1, 2} ⊆ B) → ¬({0, 3} ⊆ A ∧ {0, 2} ⊆ B) →
              A ⊆ {0, 2, 3} ∧ B ⊆ {1, 2})
            (G.1 0) (G.1 1) ha hb (fun h ↦ hG.1.1.2 ⟨hl, h⟩) fun h ↦ hG.2 ⟨hl, h⟩) hG)
        ⟨0, le_refl 2⟩
    · have htri : embFace triangleVertices (Function.Embedding.refl (Fin 1))
          (topFace 1 ![⦋1⦌, ⦋2⦌]) ∈ pairRegion := by
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> first
          | exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _)
              fun y ↦ (by decide : ∀ y : Fin 2, (![0, 3] : Fin 2 → Fin 4) y ≠ 1) y
          | exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _)
              fun y ↦ (by decide : ∀ y : Fin 2, (![0, 3] : Fin 2 → Fin 4) y ≠ 2) y
      exact isLocal_shapeMap_cubeWith j triangleVertices h₂ le_rfl htri
        (CobordismGeneral.Generation.pullFaces_inf_avoiding htri rfl rfl)
        (fun G hG ↦ CobordismGeneral.Generation.mem_inf_avoiding_or_le (s' := pairRegion)
          (v := triangleVertices) (fun G hG hl ha hb ↦
          (by decide : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)),
            {0, 3} ⊆ A → {0, 2} ⊆ B → ¬({2} ⊆ A ∧ {0, 2} ⊆ B) → ¬({1} ⊆ A ∧ {0, 2} ⊆ B) →
              A ⊆ {0, 3} ∧ B ⊆ Finset.univ)
            (G.1 0) (G.1 1) ha hb (fun h ↦ hG.1.1.2 ⟨hl, h⟩) fun h ↦ hG.2 ⟨hl, h⟩) hG)
        ⟨1, le_refl 2⟩
  exact key _ (cubeCell_le j) (CobordismGeneral.Generation.cubeWith_self j _).symm

end TangleGeneral.Higher
