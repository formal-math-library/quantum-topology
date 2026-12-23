import Canon.TangleGeneral.Values.Proofs.BirthPath.Edge
import Canon.TangleGeneral.Values.Proofs.Exports.Mirrored

/-!
# Pairs of fillers over mirrored old data with a unit

A minimum with the other sign has its old data in the mirrored configuration of a pair, whose
first box is the upper right one.  That box generates the mirrored configuration, and over mirrored
old data with a unit so does the long box.  So when over a configuration whose boundary is that of
the upper right box the boundary of a cell of paths is read up to homotopy as the long box at the
near end and given values at the far one, the pairs of fillers over it form a contractible space.

## Main definitions

* `TangleGeneral.Values.cubeMirrorCell`: the mirrored old data with the upper right box.
* `TangleGeneral.Values.mirrorRegionUpperRight`, `mirrorRegionLong`: mirrored configurations over
  old data, in the two boxes.

## Main results

* `TangleGeneral.Values.isPushout_cubeMirrorCell`, `isPushout_cubeMirrorLong`: the attaching
  squares.
* `TangleGeneral.Values.isWeakEquivalence_toUnit_pairs_fibre_of_mirroredUnit`,
  `isWeakEquivalence_toUnit_pairs_fibre_of_mirroredEdge`: the fibre of the pairs is contractible.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (toUnit)
open CobordismLow.Local (pairIndex unitIndex hullBoundary pairOld pairCell pairLong pairRegion
  pairOld_le pairOld_le_long pairCell_le pairLong_le avoiding embFace topFace boxVertices
  longVertices)
open CobordismGeneral.Generation (cubePairIndex cubeBox cubeIndex cubeWith cubeWith_le
  cubeWith_mono)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Generation (relBoundary)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.Values

/-! ### The two mirrored boxes -/

/-- The upper right box. -/
abbrev upperRightVertices :
    ∀ i : Fin 2, Fin ((unitIndex i).len + 1) ↪o Fin ((pairIndex i).len + 1) :=
  boxVertices 1 3 (by decide) 1 2 (by decide)

/-- The reflected old data with the reflected first box lie in the mirrored configuration. -/
theorem reflectFaces_pairCell_le : reflectFaces 0 pairCell ≤ mirrorRegion :=
  (reflectFaces_mono 0 pairCell_le).trans_eq reflectFaces_pairRegion

/-- The reflected old data with the reflected first box, by the boxes they avoid. -/
theorem reflectFaces_pairCell :
    reflectFaces 0 pairCell = mirrorRegion ⊓
      avoiding (k := pairIndex) ({0, 3} : Finset (Fin 4)) ({1, 2} : Finset (Fin 3)) ⊓
        avoiding (k := pairIndex) ({0, 3} : Finset (Fin 4)) ({0, 2} : Finset (Fin 3)) := by
  rw [pairCell, reflectFaces_inf, reflectFaces_inf, reflectFaces_pairRegion]
  exact congrArg₂ (· ⊓ ·)
    (congrArg (mirrorRegion ⊓ ·) (reflectFaces_avoiding ({0, 3} : Finset (Fin 4)) _
      (by decide : ({0, 3} : Finset (Fin 4)).image Fin.rev = {0, 3})))
    (reflectFaces_avoiding ({0, 3} : Finset (Fin 4)) _
      (by decide : ({0, 3} : Finset (Fin 4)).image Fin.rev = {0, 3}))

/-- The reflected old data with the long box, by the boxes they avoid. -/
theorem reflectFaces_pairLong :
    reflectFaces 0 pairLong = mirrorRegion ⊓
      avoiding (k := pairIndex) ({0, 3} : Finset (Fin 4)) ({1, 2} : Finset (Fin 3)) ⊓
        avoiding (k := pairIndex) ({1, 3} : Finset (Fin 4)) ({1, 2} : Finset (Fin 3)) := by
  rw [pairLong, reflectFaces_inf, reflectFaces_inf, reflectFaces_pairRegion]
  exact congrArg₂ (· ⊓ ·)
    (congrArg (mirrorRegion ⊓ ·) (reflectFaces_avoiding ({0, 3} : Finset (Fin 4)) _
      (by decide : ({0, 3} : Finset (Fin 4)).image Fin.rev = {0, 3})))
    (reflectFaces_avoiding ({0, 2} : Finset (Fin 4)) _
      (by decide : ({0, 2} : Finset (Fin 4)).image Fin.rev = {1, 3}))

/-- The reflected old data are those with the upper right box which avoid it. -/
theorem reflectFaces_pairOld_eq_cell :
    reflectFaces 0 pairOld = reflectFaces 0 pairCell ⊓
      avoiding (k := pairIndex) ({1, 3} : Finset (Fin 4)) ({1, 2} : Finset (Fin 3)) := by
  rw [pairOld, reflectFaces_inf]
  exact congrArg (reflectFaces 0 pairCell ⊓ ·)
    (reflectFaces_avoiding ({0, 2} : Finset (Fin 4)) _
      (by decide : ({0, 2} : Finset (Fin 4)).image Fin.rev = {1, 3}))

/-- The reflected old data are those with the long box which avoid it. -/
theorem reflectFaces_pairOld_eq_long :
    reflectFaces 0 pairOld = reflectFaces 0 pairLong ⊓
      avoiding (k := pairIndex) ({0, 3} : Finset (Fin 4)) ({0, 2} : Finset (Fin 3)) := by
  rw [pairOld_eq_inf, reflectFaces_inf]
  exact congrArg (reflectFaces 0 pairLong ⊓ ·)
    (reflectFaces_avoiding ({0, 3} : Finset (Fin 4)) _
      (by decide : ({0, 3} : Finset (Fin 4)).image Fin.rev = {0, 3}))

/-- The upper right box lies in the reflected old data with it. -/
theorem upperRight_mem :
    embFace upperRightVertices (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex) ∈
      reflectFaces 0 pairCell := by
  rw [reflectFaces_pairCell]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> first
    | exact CobordismLow.Local.embFace_mem_avoiding_one _ _ (Finset.mem_insert_self _ _) fun y ↦
          (by decide : ∀ y : Fin 2, (![1, 2] : Fin 2 → Fin 3) y ≠ 0) y
    | exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _) fun y ↦
          (by decide : ∀ y : Fin 2, (![1, 3] : Fin 2 → Fin 4) y ≠ 2) y
    | exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_insert_self _ _) fun y ↦
          (by decide : ∀ y : Fin 2, (![1, 3] : Fin 2 → Fin 4) y ≠ 0) y

/-- The long box lies in the reflected old data with it. -/
theorem mirrorLong_mem :
    embFace longVertices (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex) ∈
      reflectFaces 0 pairLong := by
  rw [reflectFaces_pairLong]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> first
    | exact CobordismLow.Local.embFace_mem_avoiding_one _ _ (Finset.mem_insert_self _ _) fun y ↦
          (by decide : ∀ y : Fin 2, (![0, 2] : Fin 2 → Fin 3) y ≠ 1) y
    | exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _) fun y ↦
          (by decide : ∀ y : Fin 2, (![0, 3] : Fin 2 → Fin 4) y ≠ 1) y
    | exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _) fun y ↦
          (by decide : ∀ y : Fin 2, (![0, 3] : Fin 2 → Fin 4) y ≠ 2) y

/-- **The upper right box generates the mirrored configuration** in every plane. -/
theorem extendsOver_mirror_cell {Y : Local.Diagram 2} (hY : IsPlane Y) :
    Local.ExtendsOver Y Set.univ (shapeMap reflectFaces_pairCell_le) := by
  have hI := fun s : Faces pairIndex ↦ isIso_reflectReading 0 Y s
  have h : Local.ExtendsOver Y Set.univ (shapeMap (reflectFaces_mono 0 pairCell_le)) :=
    (extendsOver_preimage_of_weakEquivalence hY.fibrant hY.reverse.fibrant
      (precomp_reflectReading 0 Y pairCell_le).symm (.of_isIso _) (.of_isIso _)
      (T := Set.univ) (Local.ExtendsOver.of_precomp hY.reverse.fibrant
        (isLocal_shapeMap_pairCell _ hY.reverse.isTarget))).mono fun _ _ ↦ Set.mem_univ _
  have key : ∀ (t : Faces pairIndex) (e : reflectFaces 0 pairRegion = t),
      Local.ExtendsOver Y Set.univ
        (shapeMap ((reflectFaces_mono 0 pairCell_le).trans_eq e)) := by
    rintro t rfl
    exact h
  exact key _ reflectFaces_pairRegion

/-! ### Over the cube -/

/-- The mirrored old data with the upper right box over a cube, with the boundary of the cube. -/
abbrev cubeMirrorCell (j : ℕ) : Faces (cubePairIndex j) :=
  cubeWith j mirrorRegion (reflectFaces 0 pairCell)

/-- The mirrored old data over a cube are part of those with the upper right box. -/
theorem cubeMirrorOld_le_cell (j : ℕ) : cubeMirrorOld j ≤ cubeMirrorCell j :=
  cubeWith_mono j (reflectFaces_mono 0 pairOld_le)

variable {j : ℕ}

/-- The upper right box over the cube is attached to the mirrored old data along its boundary. -/
theorem cubeBox_upperRight :
    embFace (q := cubeIndex (j + 2)) (cubeBox j upperRightVertices)
        (Function.Embedding.refl (Fin 1)) (topFace 1 _) ∈ cubeMirrorCell j ∧
      (∀ G, embFace (q := cubeIndex (j + 2)) (cubeBox j upperRightVertices)
        (Function.Embedding.refl (Fin 1)) G ∈ cubeMirrorOld j ↔
          G ∈ hullBoundary 1 (cubeIndex (j + 2))) ∧
      ∀ G ∈ cubeMirrorCell j, G ∈ cubeMirrorOld j ∨ G ≤ embFace (q := cubeIndex (j + 2))
        (cubeBox j upperRightVertices) (Function.Embedding.refl (Fin 1)) (topFace 1 _) :=
  cubeBox_attach reflectFaces_pairCell_le upperRight_mem
    (reflectFaces_pairOld_eq_cell ▸
      CobordismGeneral.Generation.pullFaces_inf_avoiding upperRight_mem rfl rfl)
    fun G hG ↦ reflectFaces_pairOld_eq_cell ▸
      CobordismGeneral.Generation.mem_inf_avoiding_or_le (q := unitIndex)
        (v := upperRightVertices) (s' := reflectFaces 0 pairCell) (fun G hG hl ha hb ↦ by
        rw [reflectFaces_pairCell] at hG
        exact (by decide : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)), {1, 3} ⊆ A →
            {1, 2} ⊆ B → ¬({1} ⊆ A ∧ {0, 1} ⊆ B) → ¬({2} ⊆ A ∧ {1, 2} ⊆ B) →
            ¬({0, 3} ⊆ A ∧ {1, 2} ⊆ B) → A ⊆ {1, 3} ∧ B ⊆ {1, 2})
          (G.1 0) (G.1 1) ha hb (fun h ↦ hG.1.1.1.1.1 ⟨hl, h⟩) (fun h ↦ hG.1.1.1.2 ⟨hl, h⟩)
          fun h ↦ hG.1.2 ⟨hl, h⟩) hG

/-- The long box over the cube is attached to the mirrored old data along its boundary. -/
theorem cubeBox_mirrorLong :
    embFace (q := cubeIndex (j + 2)) (cubeBox j longVertices)
        (Function.Embedding.refl (Fin 1)) (topFace 1 _) ∈ cubeMirrorLong j ∧
      (∀ G, embFace (q := cubeIndex (j + 2)) (cubeBox j longVertices)
        (Function.Embedding.refl (Fin 1)) G ∈ cubeMirrorOld j ↔
          G ∈ hullBoundary 1 (cubeIndex (j + 2))) ∧
      ∀ G ∈ cubeMirrorLong j, G ∈ cubeMirrorOld j ∨ G ≤ embFace (q := cubeIndex (j + 2))
        (cubeBox j longVertices) (Function.Embedding.refl (Fin 1)) (topFace 1 _) :=
  cubeBox_attach reflectFaces_pairLong_le mirrorLong_mem
    (reflectFaces_pairOld_eq_long ▸
      CobordismGeneral.Generation.pullFaces_inf_avoiding mirrorLong_mem rfl rfl)
    fun G hG ↦ reflectFaces_pairOld_eq_long ▸
      CobordismGeneral.Generation.mem_inf_avoiding_or_le (q := unitIndex)
        (v := longVertices) (s' := reflectFaces 0 pairLong) (fun G hG hl ha hb ↦ by
        rw [reflectFaces_pairLong] at hG
        exact (by decide : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)), {0, 3} ⊆ A →
            {0, 2} ⊆ B → ¬({1} ⊆ A ∧ {0, 2} ⊆ B) → ¬({2} ⊆ A ∧ {0, 2} ⊆ B) →
            ¬({0, 3} ⊆ A ∧ {1, 2} ⊆ B) → A ⊆ {0, 3} ∧ B ⊆ {0, 2})
          (G.1 0) (G.1 1) ha hb (fun h ↦ hG.1.1.1.1.2 ⟨hl, h⟩) (fun h ↦ hG.1.1.2 ⟨hl, h⟩)
          fun h ↦ hG.1.2 ⟨hl, h⟩) hG

/-- **The cube times the upper right box attached.**  The mirrored old data with that box are
their cobase change along the boundary of the cell. -/
theorem isPushout_cubeMirrorCell (j : ℕ) :
    IsPushout
      (faceBoxBoundary (cubeBox j upperRightVertices) fun G hG ↦ (cubeBox_upperRight.2.1 G).2 hG)
      (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι (shapeMap (cubeMirrorOld_le_cell j))
      (faceBox (cubeBox j upperRightVertices) cubeBox_upperRight.1) :=
  isPushout_faceBox (cubeMirrorOld_le_cell j) cubeBox_upperRight.1 cubeBox_upperRight.2.1
    cubeBox_upperRight.2.2

/-- **The cube times the long box attached** to the mirrored old data. -/
theorem isPushout_cubeMirrorLong (j : ℕ) :
    IsPushout (faceBoxBoundary (cubeBox j longVertices) fun G hG ↦ (cubeBox_mirrorLong.2.1 G).2 hG)
      (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι (shapeMap (cubeMirrorOld_le_long j))
      (faceBox (cubeBox j longVertices) cubeBox_mirrorLong.1) :=
  isPushout_faceBox (cubeMirrorOld_le_long j) cubeBox_mirrorLong.1 cubeBox_mirrorLong.2.1
    cubeBox_mirrorLong.2.2

variable {Z : Local.Diagram (j + 2)}

/-- **The upper right box generates the mirrored configuration**, also over the cube. -/
theorem extendsOver_cubeMirrorCell (hf : IsInjectivelyFibrant Z) (hS : IsNFoldSegal Z)
    (hc : SatisfiesCSS Z (Fin.last (j + 1))) :
    Local.ExtendsOver Z Set.univ
      (shapeMap (cubeWith_le j mirrorRegion (reflectFaces 0 pairCell))) :=
  (extendsOver_cubeWith reflectFaces_pairCell_le (T := fun _ _ ↦ Set.univ)
    (fun _ _ _ _ _ ↦ Set.mem_univ _) (fun _ hY ↦ extendsOver_mirror_cell hY) j hf hS hc
    (isPlane_plane hf hS hc)).mono fun _ _ ↦ Set.mem_univ _

variable (o : (mapSpace (shape (cubeMirrorOld j)).toDiagram Z) _⦋0⦌)

/-- The maps out of the mirrored configuration over given old data. -/
abbrev mirrorRegionOver : SSet.{0} :=
  pullback (mapSpace.precomp
    (shapeMap (cubeWith_le j mirrorRegion (reflectFaces 0 pairOld))) Z)
    (SSet.const (X := Δ[0]) o)

/-- The mirrored configurations over old data, in the upper right box. -/
def mirrorRegionUpperRight : mirrorRegionOver o ⟶ pullback
    (mapSpace.precomp (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι Z)
    (SSet.const (X := Δ[0]) ((mapSpace.precomp (faceBoxBoundary (cubeBox j upperRightVertices)
      fun G hG ↦ (cubeBox_upperRight.2.1 G).2 hG) Z).app _ o)) :=
  (pullback.congrHom (congrArg (mapSpace.precomp · Z)
    (Local.Sub.homOfLE_comp (shape_mono (cubeMirrorOld_le_cell j))
      (shape_mono (cubeWith_le j mirrorRegion (reflectFaces 0 pairCell)))).symm) rfl).hom ≫
      fibreAtBox (isPushout_cubeMirrorCell j)
        (shapeMap (cubeWith_le j mirrorRegion (reflectFaces 0 pairCell))) o

/-- The mirrored configurations over old data, in the long box. -/
def mirrorRegionLong : mirrorRegionOver o ⟶ pullback
    (mapSpace.precomp (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι Z)
    (SSet.const (X := Δ[0]) ((mapSpace.precomp (faceBoxBoundary (cubeBox j longVertices)
      fun G hG ↦ (cubeBox_mirrorLong.2.1 G).2 hG) Z).app _ o)) :=
  (pullback.congrHom (congrArg (mapSpace.precomp · Z)
    (Local.Sub.homOfLE_comp (shape_mono (cubeMirrorOld_le_long j))
      (shape_mono (cubeWith_le j mirrorRegion (reflectFaces 0 pairLong)))).symm) rfl).hom ≫
      fibreAtBox (isPushout_cubeMirrorLong j)
        (shapeMap (cubeWith_le j mirrorRegion (reflectFaces 0 pairLong))) o

/-- **The upper right box.**  The mirrored configurations over given old data are the fillers of
the cube times the upper right box. -/
theorem isWeakEquivalence_mirrorRegionUpperRight (hf : IsInjectivelyFibrant Z)
    (hS : IsNFoldSegal Z) (hc : SatisfiesCSS Z (Fin.last (j + 1))) :
    Canon.IsWeakEquivalence (mirrorRegionUpperRight o) :=
  (Canon.IsWeakEquivalence.of_isIso _).comp
    (isWeakEquivalence_fibreAtBox (isPushout_cubeMirrorCell j) (T := Set.univ)
      ((extendsOver_cubeMirrorCell hf hS hc).mono (Set.subset_univ _)) (Set.mem_univ _))

variable {o}

/-- **The long box.**  The mirrored configurations over old data with a unit are the fillers of
the cube times the long box. -/
theorem isWeakEquivalence_mirrorRegionLong (hf : IsInjectivelyFibrant Z) (hS : IsNFoldSegal Z)
    (hc : SatisfiesCSS Z (Fin.last (j + 1)))
    (ho : SSet.π₀.mk o ∈ cubeMirrorClasses (isPlane_plane hf hS hc)) :
    Canon.IsWeakEquivalence (mirrorRegionLong o) :=
  (Canon.IsWeakEquivalence.of_isIso _).comp
    (isWeakEquivalence_fibreAtBox (isPushout_cubeMirrorLong j)
      (extendsOver_cubeMirror hf hS hc _) ho)

/-! ### The pairs of fillers -/

variable {A B' O B R₁ R D : Local.Diagram (j + 2)}
  {i₀ : O ⟶ B} {bd : O ⟶ R₁} {r₁ : R₁ ⟶ R} {cell : B ⟶ R} {r : R ⟶ D} {i : A ⟶ B'}
  {eA : A ⟶ (shape (hullBoundary 1 (cubeIndex (j + 2)))).toDiagram}
  {eB : B' ⟶ mapSpace.corep (op (cubeIndex (j + 2)))}
  {eO : O ⟶ (shape (hullBoundary 1 (cubeIndex (j + 2)))).toDiagram}
  {eC : B ⟶ mapSpace.corep (op (cubeIndex (j + 2)))}

/-- **Pairs of fillers over mirrored old data with a unit.**  Let `φ` read the boundary of the
cell of paths from configurations with a filler of `i`, and let `u` be a weak equivalence from
the mirrored configurations on old data `o` with a unit to the fillers of `i` over `a`, as their
upper right box when `a` has its boundary.  If through `u` this reading is homotopic to their long
box at the near end with `c` at the far end, the pairs of fillers over `a` are contractible. -/
theorem isWeakEquivalence_toUnit_pairs_fibre_of_mirroredUnit (hf : IsInjectivelyFibrant Z)
    (hS : IsNFoldSegal Z) (hc : SatisfiesCSS Z (Fin.last (j + 1))) [Mono i] [Mono i₀] [Mono r₁]
    [Mono r] [IsIso eO] [IsIso eC]
    (w₀ : eO ≫ (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι = i₀ ≫ eC)
    (sq : IsPushout bd i₀ r₁ cell) (hloc : Canon.IsWeakEquivalence (mapSpace.precomp (r₁ ≫ r) Z))
    {Q : SSet.{0}} {β : Q ⟶ mapSpace A Z} {φ : pullback β (mapSpace.precomp i Z) ⟶ mapSpace R Z}
    (a : Q _⦋0⦌) (ho : SSet.π₀.mk o ∈ cubeMirrorClasses (isPlane_plane hf hS hc))
    {u : mirrorRegionOver o ⟶ pullback (mapSpace.precomp i Z)
      (SSet.const (X := Δ[0]) (β.app _ a))} (hu : Canon.IsWeakEquivalence u)
    {c : (mapSpace R₁ Z) _⦋0⦌}
    (hc₀ : (mapSpace.precomp eO Z).app _ ((mapSpace.precomp (faceBoxBoundary
      (cubeBox j longVertices) fun G hG ↦ (cubeBox_mirrorLong.2.1 G).2 hG) Z).app _ o) =
        (mapSpace.precomp bd Z).app _ c)
    (hψ : Canon.IsHomotopic (u ≫ fillersAt i β a ≫ φ)
      (mirrorRegionLong o ≫ fillersMap w₀ hc₀ ≫ withFarEnd sq c)) :
    HigherCat.IsWeakEquivalence (toUnit (pullback
      (pullback.fst φ (mapSpace.precomp r Z) ≫ pullback.fst β (mapSpace.precomp i Z))
      (SSet.const (X := Δ[0]) a))) := by
  have := Canon.mapSpace.kanComplex (X := (shape (cubeMirrorOld j)).toDiagram) hf
  have := Canon.kanComplex_point.{0}
  have := Canon.mapSpace.fibration_precomp
    (shapeMap (cubeWith_le j mirrorRegion (reflectFaces 0 pairOld))) hf
  have := Canon.fibration_pullback_snd
    (mapSpace.precomp (shapeMap (cubeWith_le j mirrorRegion (reflectFaces 0 pairOld))) Z)
    (SSet.const (X := Δ[0]) o)
  have : SSet.KanComplex (mirrorRegionOver o) := isFibrant_of_fibration (pullback.snd _ _)
  exact isWeakEquivalence_toUnit_pairs_fibre_of_farEnd hf sq hloc a
    hu
    ((isWeakEquivalence_mirrorRegionLong hf hS hc ho).comp (isWeakEquivalence_fillersMap w₀ hc₀))
    (by rw [Category.assoc]; exact hψ)

/-- **The pairs of fillers over mirrored old data with a unit, for the cell times an edge.** -/
theorem isWeakEquivalence_toUnit_pairs_fibre_of_mirroredEdge (hf : IsInjectivelyFibrant Z)
    (hS : IsNFoldSegal Z) (hc : SatisfiesCSS Z (Fin.last (j + 1))) {Q : SSet.{0}}
    {β : Q ⟶ mapSpace (HigherCat.representableBoundary (cubeIndex (j + 2))) Z}
    {φ : pullback β (mapSpace.precomp (HigherCat.representableBoundaryι (cubeIndex (j + 2))) Z) ⟶
      mapSpace (relBoundary (cubeIndex (j + 2)) (SSet.boundary 1)).toDiagram Z}
    (a : Q _⦋0⦌) (ho : SSet.π₀.mk o ∈ cubeMirrorClasses (isPlane_plane hf hS hc))
    {u : mirrorRegionOver o ⟶ pullback
      (mapSpace.precomp (HigherCat.representableBoundaryι (cubeIndex (j + 2))) Z)
      (SSet.const (X := Δ[0]) (β.app _ a))} (hu : Canon.IsWeakEquivalence u)
    (e : Fin 2)
    {c : (mapSpace (relBoundary (cubeIndex (j + 2)) (endPart e)).toDiagram Z) _⦋0⦌}
    (hc₀ : (mapSpace.precomp (boundaryCorner j) Z).app _ ((mapSpace.precomp (faceBoxBoundary
      (cubeBox j longVertices) fun G hG ↦ (cubeBox_mirrorLong.2.1 G).2 hG) Z).app _ o) =
        (mapSpace.precomp (otherEndBoundary (cubeIndex (j + 2)) e) Z).app _ c)
    (hψ : Canon.IsHomotopic
      (u ≫ fillersAt (HigherCat.representableBoundaryι (cubeIndex (j + 2))) β a ≫ φ)
      (mirrorRegionLong o ≫ fillersMap (boundaryCorner_ι j) hc₀ ≫
        withFarEnd (isPushout_otherEnd (cubeIndex (j + 2)) e) c)) :
    HigherCat.IsWeakEquivalence (toUnit (pullback
      (pullback.fst φ (mapSpace.precomp (relBoundary (cubeIndex (j + 2)) (SSet.boundary 1)).ι Z) ≫
        pullback.fst β (mapSpace.precomp (HigherCat.representableBoundaryι (cubeIndex (j + 2))) Z))
      (SSet.const (X := Δ[0]) a))) := by
  have : Mono (HigherCat.representableBoundaryι (cubeIndex (j + 2))) := by
    have : Mono (boundaryCorner j ≫ (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι) :=
      mono_comp _ _
    exact @mono_of_mono _ _ _ _ _ _ (cellCorep (cubeIndex (j + 2)))
      (by rw [← boundaryCorner_ι]; infer_instance)
  exact isWeakEquivalence_toUnit_pairs_fibre_of_mirroredUnit hf hS hc _ _
    (isWeakEquivalence_precomp_endPart _ hf e) a ho hu hc₀ hψ

end TangleGeneral.Values
