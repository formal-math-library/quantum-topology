import Canon.TangleGeneral.Values.Proofs.Exports.Pair
import Canon.TangleGeneral.Values.Proofs.Extension.Boxes

/-!
# The boxes of a configuration over a cube

The shapes of the old data over a cube with the cube times the upper left box, or times the long
box, are cobase changes of the boundary of the cell with one interval in every direction, and the
first generates the configuration.  So in a target complete in its last direction the maps out of
the configuration over given old data are the fillers of the upper left box, and, when the old
data carry a unit in the plane, also those of the long box.

## Main definitions

* `TangleGeneral.Values.faceBox`, `faceBoxBoundary`: a box in the shape of a set of faces, with
  its boundary.

## Main results

* `TangleGeneral.Values.isPushout_cubeCell`, `isPushout_cubeLong`: the attaching squares.
* `TangleGeneral.Values.extendsOver_cubeCell`: the upper left box generates the configuration.
* `TangleGeneral.Values.isWeakEquivalence_fibreAtCubeUpperLeft`,
  `isWeakEquivalence_fibreAtCubeLong`.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (Face pairIndex unitIndex hullBoundary pairOld pairCell pairLong pairRegion
  pairOld_le pairOld_le_long pairCell_le pairLong_le avoiding embFace topFace upperLeftVertices
  longVertices pullFaces)
open CobordismGeneral.Generation (cubePairIndex prefixIndex prefixVertices cubeBox cubeBox_heq
  cubeIndex cubeWith cubeWith_mono cubeOld cubeCell cubeLong cubeRegion cubeOld_le cubeCell_le
  cubeOld_le_long cubeLong_le upperLeft_mem_pairCell long_mem_pairLong)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-! ### Boxes in shapes -/

section Box

variable {N : ℕ} {K q : Fin N → SimplexCategory} {s t : Faces K}

/-- A box whose faces lie in a set of faces, in the shape of the set. -/
def faceBox (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((K i).len + 1))
    (h : embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 q) ∈ t) :
    mapSpace.corep (op q) ⟶ (shape t).toDiagram :=
  Local.Sub.lift (boxMap v) (shape t) fun {J _} g ↦
    (congrArg (· ∈ t) (labelledFace_boxMap (v := v) (J := J) g)).mpr
      (t.lower (CobordismLow.Local.embFace_mono _ _ (CobordismLow.Local.le_topFace _)) h)

/-- The faces of a box which miss an end, in the shape of a set which contains them. -/
def faceBoxBoundary (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((K i).len + 1))
    (h : ∀ G ∈ hullBoundary 1 q, embFace v (Function.Embedding.refl (Fin 1)) G ∈ s) :
    (shape (hullBoundary 1 q)).toDiagram ⟶ (shape s).toDiagram :=
  Local.Sub.lift ((shape (hullBoundary 1 q)).ι ≫ boxMap v) (shape s) fun {J _} g ↦
    (congrArg (· ∈ s) (labelledFace_boxMap (v := v) (J := J) g.1)).mpr (h _ g.2)

variable {v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((K i).len + 1)}

/-- A box attached to a set of faces along the faces which miss an end. -/
theorem isPushout_faceBox (hle : s ≤ t)
    (h : embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 q) ∈ t)
    (hmeet : ∀ G, embFace v (Function.Embedding.refl (Fin 1)) G ∈ s ↔ G ∈ hullBoundary 1 q)
    (hcover : ∀ G ∈ t, G ∈ s ∨ G ≤ embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 q)) :
    IsPushout (faceBoxBoundary v fun G hG ↦ (hmeet G).2 hG) (shape (hullBoundary 1 q)).ι
      (shapeMap hle) (faceBox v h) := by
  have hpre : Local.Sub.preimage (boxMap v) (shape s) = shape (hullBoundary 1 q) :=
    Local.Sub.ext fun {J _} g ↦
      (iff_of_eq (congrArg (· ∈ s) (labelledFace_boxMap g))).trans (hmeet _)
  have sq := Local.Sub.isPushout_attach (boxMap v) (shape_mono hle)
    (fun {J _} g ↦ (congrArg (· ∈ t) (labelledFace_boxMap (v := v) (J := J) g)).mpr
      (t.lower (CobordismLow.Local.embFace_mono _ _ (CobordismLow.Local.le_topFace _)) h))
    (fun {J l} f hf ↦ (hcover _ hf).imp id fun h ↦ exists_boxMap_eq f h)
    (fun _ _ _ _ e ↦ boxMap_injective e)
  have key : ∀ (U : Local.Sub (mapSpace.corep (op q))) (_ : U = shape (hullBoundary 1 q))
      (w : U.toDiagram ⟶ (shape s).toDiagram), w ≫ (shape s).ι = U.ι ≫ boxMap v →
      IsPushout w U.ι (shapeMap hle) (faceBox v h) →
      IsPushout (faceBoxBoundary v fun G hG ↦ (hmeet G).2 hG) (shape (hullBoundary 1 q)).ι
        (shapeMap hle) (faceBox v h) := by
    rintro U rfl w hw hsq
    rwa [show faceBoxBoundary v (fun G hG ↦ (hmeet G).2 hG) = w from
      (cancel_mono (shape s).ι).1 hw.symm]
  exact key _ hpre _ (Local.Sub.lift_ι _ _ _) sq

end Box

/-! ### The two boxes over the cube -/

variable {j : ℕ}

/-- The cube times a box of a larger set of faces meets the relative faces of the smaller in its
boundary, and covers what they leave out. -/
theorem cubeBox_attach {v : ∀ i, Fin ((unitIndex i).len + 1) ↪o Fin ((pairIndex i).len + 1)}
    {t s s' : Faces pairIndex} (hs't : s' ≤ t)
    (htop : embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex) ∈ s')
    (hpull : pullFaces v (Function.Embedding.refl (Fin 1)) s = hullBoundary 1 unitIndex)
    (hcover : ∀ G ∈ s', G ∈ s ∨
      G ≤ embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex)) :
    embFace (q := cubeIndex (j + 2)) (cubeBox j v) (Function.Embedding.refl (Fin 1))
        (topFace 1 _) ∈ cubeWith j t s' ∧
      (∀ G, embFace (q := cubeIndex (j + 2)) (cubeBox j v) (Function.Embedding.refl (Fin 1)) G ∈
        cubeWith j t s ↔ G ∈ hullBoundary 1 (cubeIndex (j + 2))) ∧
      ∀ G ∈ cubeWith j t s', G ∈ cubeWith j t s ∨
        G ≤ embFace (q := cubeIndex (j + 2)) (cubeBox j v) (Function.Embedding.refl (Fin 1))
          (topFace 1 _) := by
  have key : ∀ (k : Fin (j + 2) → SimplexCategory) (_ : prefixIndex j unitIndex = k)
      (u : ∀ i, Fin ((k i).len + 1) ↪o Fin ((cubePairIndex j i).len + 1))
      (_ : ∀ i, HEq (u i) (prefixVertices j (q := unitIndex) v i)),
      embFace u (Function.Embedding.refl (Fin 1)) (topFace 1 k) ∈ cubeWith j t s' ∧
        (∀ G, embFace u (Function.Embedding.refl (Fin 1)) G ∈ cubeWith j t s ↔
          G ∈ hullBoundary 1 k) ∧
        ∀ G ∈ cubeWith j t s', G ∈ cubeWith j t s ∨
          G ≤ embFace u (Function.Embedding.refl (Fin 1)) (topFace 1 k) := by
    rintro k rfl u hu
    obtain rfl : u = prefixVertices j v := funext fun i ↦ eq_of_heq (hu i)
    exact ⟨CobordismGeneral.Generation.embFace_prefixVertices_mem v _ hs't htop _,
      fun G ↦ SetLike.ext_iff.1
        (CobordismGeneral.Generation.pullFaces_cubeWith_eq v _ hs't htop hpull) G,
      CobordismGeneral.Generation.cubeWith_cover v _ hcover⟩
  exact key _ (CobordismGeneral.Generation.prefixIndex_const j) (cubeBox j v) (cubeBox_heq j v)

/-- The boxes of the upper left and of the long corners, over the cube. -/
theorem cubeBox_upperLeft :
    embFace (q := cubeIndex (j + 2)) (cubeBox j upperLeftVertices)
        (Function.Embedding.refl (Fin 1)) (topFace 1 _) ∈ cubeCell j ∧
      (∀ G, embFace (q := cubeIndex (j + 2)) (cubeBox j upperLeftVertices)
        (Function.Embedding.refl (Fin 1)) G ∈ cubeOld j ↔
          G ∈ hullBoundary 1 (cubeIndex (j + 2))) ∧
      ∀ G ∈ cubeCell j, G ∈ cubeOld j ∨ G ≤ embFace (q := cubeIndex (j + 2))
        (cubeBox j upperLeftVertices) (Function.Embedding.refl (Fin 1)) (topFace 1 _) :=
  cubeBox_attach pairCell_le upperLeft_mem_pairCell
    (CobordismGeneral.Generation.pullFaces_inf_avoiding upperLeft_mem_pairCell rfl rfl)
    fun G hG ↦ CobordismGeneral.Generation.mem_inf_avoiding_or_le (q := unitIndex)
      (v := upperLeftVertices) (s' := pairCell) (fun G hG hl ha hb ↦
      (by decide : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)), {0, 2} ⊆ A → {1, 2} ⊆ B →
          ¬({2} ⊆ A ∧ {0, 2} ⊆ B) → ¬({1} ⊆ A ∧ {1, 2} ⊆ B) →
          ¬({0, 3} ⊆ A ∧ {1, 2} ⊆ B) → A ⊆ {0, 2} ∧ B ⊆ {1, 2})
        (G.1 0) (G.1 1) ha hb (fun h ↦ hG.1.1.1.1.2 ⟨hl, h⟩) (fun h ↦ hG.1.1.1.2 ⟨hl, h⟩)
        fun h ↦ hG.1.2 ⟨hl, h⟩) hG

/-- The long box over the cube is attached to the old data along its boundary. -/
theorem cubeBox_long :
    embFace (q := cubeIndex (j + 2)) (cubeBox j longVertices)
        (Function.Embedding.refl (Fin 1)) (topFace 1 _) ∈ cubeLong j ∧
      (∀ G, embFace (q := cubeIndex (j + 2)) (cubeBox j longVertices)
        (Function.Embedding.refl (Fin 1)) G ∈ cubeOld j ↔
          G ∈ hullBoundary 1 (cubeIndex (j + 2))) ∧
      ∀ G ∈ cubeLong j, G ∈ cubeOld j ∨ G ≤ embFace (q := cubeIndex (j + 2))
        (cubeBox j longVertices) (Function.Embedding.refl (Fin 1)) (topFace 1 _) :=
  cubeBox_attach pairLong_le long_mem_pairLong
    (pairOld_eq_inf ▸
      CobordismGeneral.Generation.pullFaces_inf_avoiding long_mem_pairLong rfl rfl)
    fun G hG ↦ pairOld_eq_inf ▸
      CobordismGeneral.Generation.mem_inf_avoiding_or_le (q := unitIndex)
        (v := longVertices) (s' := pairLong) (fun G hG hl ha hb ↦
      (by decide : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)), {0, 3} ⊆ A → {0, 2} ⊆ B →
          ¬({2} ⊆ A ∧ {0, 2} ⊆ B) → ¬({1} ⊆ A ∧ {0, 2} ⊆ B) →
          ¬({0, 3} ⊆ A ∧ {1, 2} ⊆ B) → A ⊆ {0, 3} ∧ B ⊆ {0, 2})
        (G.1 0) (G.1 1) ha hb (fun h ↦ hG.1.1.1.1.2 ⟨hl, h⟩) (fun h ↦ hG.1.1.2 ⟨hl, h⟩)
        fun h ↦ hG.1.2 ⟨hl, h⟩) hG

/-- **The cube times the upper left box attached.**  The old data with that box are their cobase
change along the boundary of the cell. -/
theorem isPushout_cubeCell (j : ℕ) :
    IsPushout
      (faceBoxBoundary (cubeBox j upperLeftVertices) fun G hG ↦ (cubeBox_upperLeft.2.1 G).2 hG)
      (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι (shapeMap (cubeOld_le j))
      (faceBox (cubeBox j upperLeftVertices) cubeBox_upperLeft.1) :=
  isPushout_faceBox (cubeOld_le j) cubeBox_upperLeft.1 cubeBox_upperLeft.2.1 cubeBox_upperLeft.2.2

/-- **The cube times the long box attached.**  The old data with the long box are their cobase
change along the boundary of the cell. -/
theorem isPushout_cubeLong (j : ℕ) :
    IsPushout (faceBoxBoundary (cubeBox j longVertices) fun G hG ↦ (cubeBox_long.2.1 G).2 hG)
      (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι (shapeMap (cubeOld_le_long j))
      (faceBox (cubeBox j longVertices) cubeBox_long.1) :=
  isPushout_faceBox (cubeOld_le_long j) cubeBox_long.1 cubeBox_long.2.1 cubeBox_long.2.2

/-! ### Fibres over given old data -/

variable {Z : Local.Diagram (j + 2)}

/-- **The upper left box generates the configuration**, also over the cube. -/
theorem extendsOver_cubeCell (hf : Canon.IsInjectivelyFibrant Z) (hS : IsNFoldSegal Z)
    (hc : SatisfiesCSS Z (Fin.last (j + 1))) :
    Local.ExtendsOver Z Set.univ (shapeMap (cubeCell_le j)) :=
  (extendsOver_cubeWith pairCell_le (T := fun _ _ ↦ Set.univ) (fun _ _ _ _ _ ↦ Set.mem_univ _)
    (fun Y hY ↦ Local.ExtendsOver.of_precomp hY.fibrant
      (isLocal_shapeMap_pairCell Y hY.isTarget))
    j hf hS hc (isPlane_plane hf hS hc)).mono fun _ _ ↦ Set.mem_univ _

/-- **The upper left box over the cube.**  The maps out of the configuration over given old data
are the fillers of the cube times the upper left box. -/
theorem isWeakEquivalence_fibreAtCubeUpperLeft (hf : Canon.IsInjectivelyFibrant Z)
    (hS : IsNFoldSegal Z) (hc : SatisfiesCSS Z (Fin.last (j + 1)))
    (o : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌) :
    Canon.IsWeakEquivalence (fibreAtBox (isPushout_cubeCell j) (shapeMap (cubeCell_le j)) o) :=
  isWeakEquivalence_fibreAtBox (isPushout_cubeCell j) (T := Set.univ)
    ((extendsOver_cubeCell hf hS hc).mono (Set.subset_univ _)) (Set.mem_univ _)

/-- **The long box over the cube.**  The maps out of the configuration over old data with a unit
in the plane are the fillers of the cube times the long box. -/
theorem isWeakEquivalence_fibreAtCubeLong (hf : Canon.IsInjectivelyFibrant Z)
    (hS : IsNFoldSegal Z) (hc : SatisfiesCSS Z (Fin.last (j + 1)))
    {o : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌}
    (ho : SSet.π₀.mk o ∈ cubeUnitClasses (isPlane_plane hf hS hc)) :
    Canon.IsWeakEquivalence (fibreAtBox (isPushout_cubeLong j) (shapeMap (cubeLong_le j)) o) :=
  isWeakEquivalence_fibreAtBox (isPushout_cubeLong j) (extendsOver_cubePair hf hS hc) ho

end TangleGeneral.Values
