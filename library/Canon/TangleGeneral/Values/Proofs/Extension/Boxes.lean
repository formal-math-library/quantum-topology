import Canon.CobordismGeneral.Generation.Proofs.Configuration.CubePair
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairBoxes
import Canon.TangleGeneral.Values.Proofs.BaseStep.LongEdge
import Canon.TangleGeneral.Values.Proofs.Extension.Pair

/-!
# The boxes of a configuration with a unit in a plane

The shape of the old data with the upper left box and that with the long box are cobase changes
of the boundary of the unit cell, and the first generates the configuration.  So in a plane the
maps out of the configuration over given old data are the fillers of the upper left box and, over
unit data, also the fillers of the long box.

## Main definitions

* `TangleGeneral.Values.shapeBox`, `shapeBoxBoundary`: a box of the configuration in a shape, with
  its boundary.
* `TangleGeneral.Values.fibreAtBox`: from maps over given old data to fillers of a box.

## Main results

* `TangleGeneral.Values.isPushout_pairCell`, `isPushout_pairLong`: the attaching squares.
* `TangleGeneral.Values.isLocal_shapeMap_pairRows`: the two rows generate the configuration.
* `TangleGeneral.Values.isWeakEquivalence_fibreAtUpperLeft`, `isWeakEquivalence_fibreAtLong`.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open CobordismLow.Local (Face pairIndex unitIndex pairOld pairCell pairLong pairRegion pairOld_le
  pairCell_le pairOld_le_long pairLong_le avoiding embFace topFace boxVertices upperLeftVertices
  longVertices)
open CobordismGeneral.Generation (upperLeft_mem_pairCell long_mem_pairLong)
open Canon (mapSpace componentsSubcomplex componentsLift IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.Values

/-! ### The attaching squares -/

/-- The boundary of the unit cell. -/
abbrev unitBoundary : Local.Sub (mapSpace.corep (op unitIndex)) :=
  shape (CobordismLow.Local.boundary 1 unitIndex)

variable {v : ∀ i : Fin 2, Fin ((unitIndex i).len + 1) ↪o Fin ((pairIndex i).len + 1)}
  {s t : Faces pairIndex}

/-- A box which lies in a set of faces, in its shape. -/
def shapeBox (v : ∀ i : Fin 2, Fin ((unitIndex i).len + 1) ↪o Fin ((pairIndex i).len + 1))
    (h : embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex) ∈ t) :
    mapSpace.corep (op unitIndex) ⟶ (shape t).toDiagram :=
  Local.Sub.lift (boxMap v) (shape t) fun {J _} g ↦
    (congrArg (· ∈ t) (labelledFace_boxMap (v := v) (J := J) g)).mpr
      (CobordismLow.Local.embFace_mem h _)

/-- The boundary of a box, in a shape which contains it. -/
def shapeBoxBoundary (v : ∀ i : Fin 2, Fin ((unitIndex i).len + 1) ↪o Fin ((pairIndex i).len + 1))
    (h : ∀ G ∈ CobordismLow.Local.boundary 1 unitIndex,
      embFace v (Function.Embedding.refl (Fin 1)) G ∈ s) :
    unitBoundary.toDiagram ⟶ (shape s).toDiagram :=
  Local.Sub.lift (unitBoundary.ι ≫ boxMap v) (shape s) fun {J _} g ↦
    (congrArg (· ∈ s) (labelledFace_boxMap (v := v) (J := J) g.1)).mpr (h _ g.2)

/-- A box attached to a set of faces along its boundary. -/
theorem isPushout_shapeBox (hle : s ≤ t)
    (h : embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex) ∈ t)
    (hmeet : ∀ G, embFace v (Function.Embedding.refl (Fin 1)) G ∈ s ↔
      G ∈ CobordismLow.Local.boundary 1 unitIndex)
    (hcover : ∀ G ∈ t, G ∈ s ∨
      G ≤ embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex)) :
    IsPushout (shapeBoxBoundary v fun G hG ↦ (hmeet G).2 hG) unitBoundary.ι (shapeMap hle)
      (shapeBox v h) := by
  have hpre : Local.Sub.preimage (boxMap v) (shape s) = unitBoundary :=
    Local.Sub.ext fun {J _} g ↦
      (iff_of_eq (congrArg (· ∈ s) (labelledFace_boxMap g))).trans (hmeet _)
  have sq := Local.Sub.isPushout_attach (boxMap v) (shape_mono hle)
    (fun {J _} g ↦ (congrArg (· ∈ t) (labelledFace_boxMap (v := v) (J := J) g)).mpr
      (CobordismLow.Local.embFace_mem h _))
    (fun {J l} f hf ↦ (hcover _ hf).imp id fun h ↦ exists_boxMap_eq f h)
    (fun _ _ _ _ e ↦ boxMap_injective e)
  have key : ∀ (U : Local.Sub (mapSpace.corep (op unitIndex))) (_ : U = unitBoundary)
      (w : U.toDiagram ⟶ (shape s).toDiagram), w ≫ (shape s).ι = U.ι ≫ boxMap v →
      IsPushout w U.ι (shapeMap hle) (shapeBox v h) →
      IsPushout (shapeBoxBoundary v fun G hG ↦ (hmeet G).2 hG) unitBoundary.ι (shapeMap hle)
        (shapeBox v h) := by
    rintro U rfl w hw hsq
    rwa [show shapeBoxBoundary v (fun G hG ↦ (hmeet G).2 hG) = w from
      (cancel_mono (shape s).ι).1 hw.symm]
  exact key _ hpre _ (Local.Sub.lift_ι _ _ _) sq

/-- A box meets a set of faces which avoids exactly it in its boundary. -/
theorem embFace_mem_inf_avoiding_iff {a : Finset (Fin ((pairIndex 0).len + 1))}
    {b : Finset (Fin ((pairIndex 1).len + 1))}
    (h : embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex) ∈ t)
    (hs : s = t ⊓ avoiding (k := pairIndex) a b)
    (ha : ({0, 1} : Finset (Fin 2)).map (v 0).toEmbedding = a)
    (hb : ({0, 1} : Finset (Fin 2)).map (v 1).toEmbedding = b) (G : Face 1 unitIndex) :
    embFace v (Function.Embedding.refl (Fin 1)) G ∈ s ↔
      G ∈ CobordismLow.Local.boundary 1 unitIndex := by
  rw [CobordismLow.Local.boundary_eq_hullBoundary, CobordismLow.Local.hullBoundary_eq_avoiding,
    hs]
  exact Iff.trans ⟨fun h ↦ h.2, fun h' ↦ ⟨CobordismLow.Local.embFace_mem h G, h'⟩⟩
    (CobordismLow.Local.embFace_mem_avoiding v (G := G) (a := a) (b := b) ha hb)

/-- The faces with a box are those of the box, as soon as their vertices are among its own. -/
theorem mem_or_le_embFace {a : Finset (Fin ((pairIndex 0).len + 1))}
    {b : Finset (Fin ((pairIndex 1).len + 1))} (hs : s = t ⊓ avoiding (k := pairIndex) a b)
    (h : ∀ G ∈ t, 0 ∈ G.2 → a ⊆ G.1 0 → b ⊆ G.1 1 → ∀ i,
      G.1 i ⊆ (Finset.univ : Finset (Fin 2)).map (v i).toEmbedding) :
    ∀ G ∈ t, G ∈ s ∨ G ≤ embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex) :=
  fun G hG ↦ by
    by_cases h' : G ∈ avoiding (k := pairIndex) a b
    · exact Or.inl (hs ▸ ⟨hG, h'⟩)
    · obtain ⟨hl, ha, hb⟩ := not_not.1 h'
      exact Or.inr ⟨h G hG hl ha hb, fun β _ ↦ Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩

/-- The old data are those with the long box which avoid it. -/
theorem pairOld_eq_inf :
    pairOld = pairLong ⊓
      avoiding (k := pairIndex) ({0, 3} : Finset (Fin 4)) ({0, 2} : Finset (Fin 3)) := by
  simp only [pairOld, pairCell, pairLong, inf_comm, inf_left_comm]

/-- The old data and the upper left box make up the old data with that box. -/
theorem isPushout_pairCell :
    IsPushout (shapeBoxBoundary upperLeftVertices fun G hG ↦
        (embFace_mem_inf_avoiding_iff upperLeft_mem_pairCell (s := pairOld) rfl rfl rfl G).2 hG)
      unitBoundary.ι (shapeMap pairOld_le) (shapeBox upperLeftVertices upperLeft_mem_pairCell) :=
  isPushout_shapeBox pairOld_le upperLeft_mem_pairCell
    (embFace_mem_inf_avoiding_iff upperLeft_mem_pairCell rfl rfl rfl)
    (mem_or_le_embFace rfl fun G hG hl ha hb i ↦ by
      have key : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)), ({0, 2} : Finset (Fin 4)) ⊆ A →
          ({1, 2} : Finset (Fin 3)) ⊆ B → ¬({1} ⊆ A ∧ {1, 2} ⊆ B) →
          ¬({2} ⊆ A ∧ {0, 2} ⊆ B) → ¬({0, 3} ⊆ A ∧ {1, 2} ⊆ B) →
          A ⊆ {0, 2} ∧ B ⊆ {1, 2} := by decide
      obtain ⟨⟨⟨⟨⟨-, h₁⟩, h₂⟩, -⟩, h₃⟩, -⟩ := hG
      obtain ⟨hA, hB⟩ := key _ _ ha hb (fun e ↦ h₂ ⟨hl, e⟩) (fun e ↦ h₁ ⟨hl, e⟩)
        fun e ↦ h₃ ⟨hl, e⟩
      match i with
      | 0 => exact hA
      | 1 => exact hB)

/-- The old data and the long box make up the old data with that box. -/
theorem isPushout_pairLong :
    IsPushout (shapeBoxBoundary longVertices fun G hG ↦
        (embFace_mem_inf_avoiding_iff long_mem_pairLong pairOld_eq_inf rfl rfl G).2 hG)
      unitBoundary.ι (shapeMap pairOld_le_long) (shapeBox longVertices long_mem_pairLong) :=
  isPushout_shapeBox pairOld_le_long long_mem_pairLong
    (embFace_mem_inf_avoiding_iff long_mem_pairLong pairOld_eq_inf rfl rfl)
    (mem_or_le_embFace pairOld_eq_inf fun G hG hl ha hb i ↦ by
      have key : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)), ({0, 3} : Finset (Fin 4)) ⊆ A →
          ({0, 2} : Finset (Fin 3)) ⊆ B → ¬({2} ⊆ A ∧ {0, 2} ⊆ B) →
          ¬({1} ⊆ A ∧ {0, 2} ⊆ B) → ¬({0, 3} ⊆ A ∧ {1, 2} ⊆ B) →
          A ⊆ {0, 3} ∧ B ⊆ {0, 2} := by decide
      obtain ⟨⟨⟨⟨⟨-, h₁⟩, -⟩, h₂⟩, h₃⟩, -⟩ := hG
      obtain ⟨hA, hB⟩ := key _ _ ha hb (fun e ↦ h₁ ⟨hl, e⟩) (fun e ↦ h₂ ⟨hl, e⟩)
        fun e ↦ h₃ ⟨hl, e⟩
      match i with
      | 0 => exact hA
      | 1 => exact hB)

/-- The faces of the configuration in one of its two rows. -/
abbrev pairRows : Faces pairIndex :=
  pairRegion ⊓ avoiding (k := pairIndex) ({0, 3} : Finset (Fin 4)) ({0, 2} : Finset (Fin 3))

/-- **The rows generate the configuration**, by the triangle of their long boxes. -/
theorem isLocal_shapeMap_pairRows :
    Local.IsLocal (shapeMap (inf_le_left : pairRows ≤ pairRegion)) := by
  have htri : embFace CobordismLow.Local.triangleVertices (Function.Embedding.refl (Fin 1))
      (topFace 1 ![⦋1⦌, ⦋2⦌]) ∈ pairRegion := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> first
      | exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _)
          fun y ↦ (by decide : ∀ y : Fin 2, (![0, 3] : Fin 2 → Fin 4) y ≠ 1) y
      | exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _)
          fun y ↦ (by decide : ∀ y : Fin 2, (![0, 3] : Fin 2 → Fin 4) y ≠ 2) y
  refine isLocal_shapeMap_of_box inf_le_left CobordismLow.Local.triangleVertices (i := 1)
    le_rfl htri (fun G hG ↦ ?_) fun G ↦ ?_
  · by_cases h : G ∈ avoiding (k := pairIndex) ({0, 3} : Finset (Fin 4)) ({0, 2} : Finset (Fin 3))
    · exact Or.inl ⟨hG, h⟩
    · obtain ⟨hl, ha, hb⟩ := not_not.1 h
      have key : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)), ({0, 3} : Finset (Fin 4)) ⊆ A →
          ({0, 2} : Finset (Fin 3)) ⊆ B → ¬({2} ⊆ A ∧ {0, 2} ⊆ B) →
          ¬({1} ⊆ A ∧ {0, 2} ⊆ B) → A ⊆ {0, 3} := by decide
      have hA := key _ _ ha hb (fun e ↦ hG.1.1.2 ⟨hl, e⟩) fun e ↦ hG.2 ⟨hl, e⟩
      refine Or.inr ⟨fun i ↦ ?_, fun β _ ↦ Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩
      match i with
      | 0 => exact hA
      | 1 => exact fun x _ ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩
  · rw [CobordismLow.Local.hullBoundary_eq_avoiding,
      ← CobordismLow.Local.embFace_mem_avoiding (k := pairIndex)
        CobordismLow.Local.triangleVertices
        (a := ({0, 3} : Finset (Fin 4))) (b := ({0, 2} : Finset (Fin 3))) (by rfl) (by rfl)]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨pairRegion.lower (CobordismLow.Local.embFace_mono _ _
      (CobordismLow.Local.le_topFace G)) htri, h⟩⟩

/-- The two steps from the old data with the upper left box to the configuration. -/
theorem isLocal_shapeMap_pairCell : Local.IsLocal (shapeMap pairCell_le) := by
  have h₁ : pairCell ≤ pairRows := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have hs₁ : pairCell = pairRows ⊓
      avoiding (k := pairIndex) ({0, 3} : Finset (Fin 4)) ({1, 2} : Finset (Fin 3)) := by
    simp only [pairCell, pairRows, inf_comm, inf_left_comm]
  rw [show shapeMap pairCell_le =
      shapeMap h₁ ≫ shapeMap (inf_le_left : pairRows ≤ pairRegion) from
    (Local.Sub.homOfLE_comp (shape_mono h₁) (shape_mono inf_le_left)).symm]
  have hrow : embFace CobordismLow.Local.rowVertices (Function.Embedding.refl (Fin 1))
      (topFace 1 ![⦋2⦌, ⦋1⦌]) ∈ pairRows := by
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> first
      | exact CobordismLow.Local.embFace_mem_avoiding_one _ _ (Finset.mem_insert_self _ _)
          fun y ↦ Fin.succ_ne_zero y
      | exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _)
          fun y ↦ (by decide : ∀ y : Fin 3, (![0, 2, 3] : Fin 3 → Fin 4) y ≠ 1) y
  refine Local.IsLocal.comp (isLocal_shapeMap_of_box h₁ CobordismLow.Local.rowVertices (i := 0)
      le_rfl hrow (fun G hG ↦ ?_) fun G ↦ ?_) isLocal_shapeMap_pairRows
  · by_cases h : G ∈ avoiding (k := pairIndex) ({0, 3} : Finset (Fin 4)) ({1, 2} : Finset (Fin 3))
    · exact Or.inl (hs₁ ▸ ⟨hG, h⟩)
    · obtain ⟨hl, ha, hb⟩ := not_not.1 h
      have key : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)), ({0, 3} : Finset (Fin 4)) ⊆ A →
          ({1, 2} : Finset (Fin 3)) ⊆ B → ¬({1} ⊆ A ∧ {1, 2} ⊆ B) →
          ¬({0, 3} ⊆ A ∧ {0, 2} ⊆ B) → A ⊆ {0, 2, 3} ∧ B ⊆ {1, 2} := by decide
      obtain ⟨hA, hB⟩ := key _ _ ha hb (fun e ↦ hG.1.1.2 ⟨hl, e⟩) fun e ↦ hG.2 ⟨hl, e⟩
      refine Or.inr ⟨fun i ↦ ?_, fun β _ ↦ Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩
      match i with
      | 0 => exact hA
      | 1 => exact hB
  · rw [CobordismLow.Local.hullBoundary_eq_avoiding, hs₁,
      ← CobordismLow.Local.embFace_mem_avoiding (k := pairIndex) CobordismLow.Local.rowVertices
        (a := ({0, 3} : Finset (Fin 4))) (b := ({1, 2} : Finset (Fin 3))) (by rfl) (by rfl)]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨LowerSet.lower pairRows (CobordismLow.Local.embFace_mono _ _
      (CobordismLow.Local.le_topFace G)) hrow, h⟩⟩

/-! ### Fibres over given old data -/

section Fibre

variable {J : Type} [SmallCategory J] {Z X P W O B : J ⥤ SSet.{0}} {a : X ⟶ P} {e : P ⟶ W}

/-- Over a map in chosen components, an extension property makes restriction a weak equivalence
of the maps over it. -/
theorem isWeakEquivalence_fibre_of_extendsOver {T : Set (SSet.π₀ (mapSpace X Z))}
    (h : Local.ExtendsOver Z (Local.classesOver Z a T) e) {o : (mapSpace X Z) _⦋0⦌}
    (ho : SSet.π₀.mk o ∈ T) :
    Canon.IsWeakEquivalence (pullback.map (mapSpace.precomp (a ≫ e) Z) (SSet.const (X := Δ[0]) o)
      (mapSpace.precomp a Z) (SSet.const o) (mapSpace.precomp e Z) (𝟙 _) (𝟙 _)
      (by simp [Canon.mapSpace.precomp_comp]) (by simp)) := by
  refine .of_rlp fun A K i hi ↦ ⟨fun {u v} sq ↦ ?_⟩
  have : Mono i := hi
  have e₁ : (u ≫ pullback.fst _ _) ≫ mapSpace.precomp e Z = i ≫ v ≫ pullback.fst _ _ := by
    rw [← reassoc_of% sq.w]
    simp [pullback.map, pullback.lift_fst]
  have hv : v ≫ pullback.fst _ _ ≫ mapSpace.precomp a Z = SSet.const o := by
    rw [pullback.condition, ← Category.assoc, SSet.comp_const]
  obtain ⟨w, hw, hw'⟩ := h i _ _ e₁ fun z ↦ Local.mk_mem_classesOver.2 (by
    rw [← NatTrans.comp_app_apply, Category.assoc, hv]
    simpa [SSet.const_app] using ho)
  refine CommSq.HasLift.mk' ⟨pullback.lift w (v ≫ pullback.snd _ _) ?_, ?_, ?_⟩
  · rw [Canon.mapSpace.precomp_comp, reassoc_of% hw', Category.assoc, pullback.condition]
  · exact pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, hw])
      (by rw [Category.assoc, pullback.lift_snd, ← reassoc_of% sq.w]
          simp [pullback.map, pullback.lift_snd])
  · exact pullback.hom_ext
      (by simp [pullback.map, pullback.lift_fst, pullback.lift_fst_assoc, hw'])
      (by simp [pullback.map, pullback.lift_snd])

variable {i : O ⟶ B} {w : O ⟶ X} {c : B ⟶ P}

/-- From the maps out of `W` over a given map of the old diagram to the fillers of a cell attached
to it. -/
abbrev fibreAtBox (sq : IsPushout w i a c) (e : P ⟶ W) (o : (mapSpace X Z) _⦋0⦌) :
    pullback (mapSpace.precomp (a ≫ e) Z) (SSet.const (X := Δ[0]) o) ⟶
      pullback (mapSpace.precomp i Z)
        (SSet.const (X := Δ[0]) ((mapSpace.precomp w Z).app _ o)) :=
  pullback.map _ _ _ _ (mapSpace.precomp (c ≫ e) Z) (𝟙 _) (mapSpace.precomp w Z)
    (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, ← Category.assoc,
      sq.w, Category.assoc])
    (by rw [SSet.const_comp, Category.id_comp])

/-- A cell attached to the old diagram carries all the maps over given old data as soon as
restriction to that cell does. -/
theorem isWeakEquivalence_fibreAtBox (sq : IsPushout w i a c) {T : Set (SSet.π₀ (mapSpace X Z))}
    (h : Local.ExtendsOver Z (Local.classesOver Z a T) e) {o : (mapSpace X Z) _⦋0⦌}
    (ho : SSet.π₀.mk o ∈ T) : Canon.IsWeakEquivalence (fibreAtBox sq e o) := by
  have hf := isWeakEquivalence_fibre_of_extendsOver h ho
  let k := ((IsPullback.of_hasPullback (mapSpace.precomp a Z)
    (SSet.const (X := Δ[0]) o)).paste_horiz
      (Canon.mapSpace.isPullback_precomp sq Z).flip).isoPullback ≪≫
    pullback.congrHom rfl (SSet.const_comp o (mapSpace.precomp w Z))
  have e' : fibreAtBox sq e o = pullback.map (mapSpace.precomp (a ≫ e) Z) (SSet.const o)
      (mapSpace.precomp a Z) (SSet.const o) (mapSpace.precomp e Z) (𝟙 _) (𝟙 _)
      (by simp [Canon.mapSpace.precomp_comp]) (by simp) ≫ k.hom := by
    apply pullback.hom_ext <;>
      simp [fibreAtBox, k, pullback.map, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, Canon.mapSpace.precomp_comp]
  exact e' ▸ hf.comp (.of_isIso k.hom)

end Fibre

variable {Y : Local.Diagram 2}

/-- **The upper left box.**  In a plane the maps out of the configuration over given old data are
the fillers of the upper left box. -/
theorem isWeakEquivalence_fibreAtUpperLeft (hY : IsPlane Y)
    (o : (mapSpace (shape pairOld).toDiagram Y) _⦋0⦌) :
    Canon.IsWeakEquivalence (fibreAtBox isPushout_pairCell (shapeMap pairCell_le) o) :=
  isWeakEquivalence_fibreAtBox isPushout_pairCell (T := Set.univ)
    (Local.ExtendsOver.of_precomp hY.fibrant (isLocal_shapeMap_pairCell Y hY.isTarget))
    (Set.mem_univ _)

/-- **The long box.**  In a plane the maps out of the configuration over unit old data are the
fillers of the long box. -/
theorem isWeakEquivalence_fibreAtLong (hY : IsPlane Y)
    {o : (mapSpace (shape pairOld).toDiagram Y) _⦋0⦌} (ho : SSet.π₀.mk o ∈ unitClasses hY) :
    Canon.IsWeakEquivalence (fibreAtBox isPushout_pairLong (shapeMap pairLong_le) o) :=
  isWeakEquivalence_fibreAtBox isPushout_pairLong (extendsOver_pair hY) ho

end TangleGeneral.Values
