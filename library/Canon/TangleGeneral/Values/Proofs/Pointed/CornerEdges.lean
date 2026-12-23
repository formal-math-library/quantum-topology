import Canon.TangleGeneral.Values.Proofs.BaseStep.LongEdge
import Canon.TangleGeneral.Values.Proofs.Pointed.AlignedFibre

/-!
# Based boundary data are pairs of based short edges

A plane sees the boundary of the corner as its sides, and the sides are the sides with the left
short edge with the right one attached along its two ends.  So based maps out of the boundary are,
up to equivalence, pairs of based short edges.

## Main results

* `TangleGeneral.Values.isIso_sidesEdges`: based sides are pairs of based short edges.
* `TangleGeneral.Values.isWeakEquivalence_basedShortEdges`: **based maps out of the boundary are
  pairs of based short edges.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (lift)
open CobordismLow (Local.pairIndex Local.cornerBoundary Local.cornerSides_le)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- The base lies in the sides. -/
theorem cornerBase_le_sides : cornerBase ≤ CobordismLow.Local.cornerSides :=
  cornerBase_le_left.trans CobordismLow.Local.cornerLeft_le

/-- The right short edge lies in the sides. -/
theorem rightEdge_mem_sides :
    labelledFace (topEdge 2 3 (by decide)) ∈ CobordismLow.Local.cornerSides :=
  topEdge_mem_cornerRight.1

variable {J : (Fin 2 → SimplexCategory)ᵒᵖ}

/-- A face of the sides outside those with the left short edge is a face of the right one. -/
theorem mem_cornerLeft_or_of_sides {g : op Local.pairIndex ⟶ J}
    (hg : labelledFace g ∈ CobordismLow.Local.cornerSides) :
    labelledFace g ∈ CobordismLow.Local.cornerLeft ∨
      ∃ a, topEdge 2 3 (by decide) ≫ a = g := by
  by_cases hl : ({2, 3} : Finset (Fin 4)) ⊆ (labelledFace g).1 0 ∧
      ({1} : Finset (Fin 3)) ⊆ (labelledFace g).1 1
  swap
  · exact Or.inl ⟨hg, fun h ↦ hl h.2⟩
  refine (mem_cornerBase_or_of_right (g := g) ⟨hg, fun h ↦ hg.2 ⟨h.1, ?_, h.2.2⟩⟩).imp_left
    fun h ↦ h.1
  exact Finset.insert_subset (h.2.1 (Finset.mem_insert_self _ _))
    ((Finset.subset_insert _ _).trans hl.1)

/-- A face of the right short edge in the sides with the left one is one of its two ends. -/
theorem faceTrace_left_mem_iff {l : SimplexCategoryᵒᵖ}
    (a : ((mapSpace.corep (op (DualPart.cellIndex 1 0))).obj J).obj l) :
    (faceTrace CobordismLow.Local.cornerLeft (topEdge 2 3 (by decide))
        rightEdge_mem_sides).Mem
        a ↔
      (faceTrace cornerBase (topEdge 2 3 (by decide))
        rightEdge_mem_sides).Mem
        a :=
  ⟨fun h ↦ ⟨h, cornerRight.lower (labelledFace_comp_le _ a) topEdge_mem_cornerRight⟩, fun h ↦ h.1⟩

variable {Y : Local.Diagram 2} (hY : IsPlane Y) (y : NUpleSimplicialSpace.Obj Y)

include hY in
/-- Based boundary data are based sides. -/
theorem isWeakEquivalence_basedShrink_cornerSides :
    Canon.IsWeakEquivalence (basedShrink Y y cornerBase_le_sides Local.cornerSides_le) := by
  have := Canon.mapSpace.fibration_precomp (shapeMap Local.cornerSides_le) hY.fibrant
  have := Canon.mapSpace.kanComplex (X := (shape CobordismLow.Local.cornerSides).toDiagram)
    hY.fibrant
  have sq : IsPullback (basedShrink Y y cornerBase_le_sides Local.cornerSides_le)
      (pullback.fst _ _) (pullback.fst _ _)
      (mapSpace.precomp (shapeMap Local.cornerSides_le) Y) :=
    isPullback_fibre_comp _ _ (by rw [← Canon.mapSpace.precomp_comp]; rfl) _
      (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans (Category.comp_id _))
  exact .of_rlp (MorphismProperty.of_isPullback sq.flip
    hY.isWeakEquivalence_precomp_cornerSides_le.rlp_of_fibration)

/-- The based maps out of the part of the right short edge in the sides with the left one are a
point. -/
theorem isIso_trace_rightEdge :
    IsIso (pullback.snd (mapSpace.precomp (Local.Sub.homOfLE (faceTrace_mono cornerBase_le_left
        (topEdge 2 3 (by decide)) rightEdge_mem_sides)) Y)
      (SSet.const (constVertex (faceTrace cornerBase (topEdge 2 3 (by decide))
        rightEdge_mem_sides).toDiagram y) : Δ[0] ⟶ _)) := by
  let le := faceTrace_mono cornerBase_le_left (topEdge 2 3 (by decide)) rightEdge_mem_sides
  let f := Local.Sub.homOfLE le
  let g : (faceTrace CobordismLow.Local.cornerLeft (topEdge 2 3 (by decide))
      rightEdge_mem_sides).toDiagram ⟶ _ :=
    Local.Sub.homOfLE fun _ _ a ha ↦ (faceTrace_left_mem_iff a).1 ha
  have hfg : f ≫ g = 𝟙 _ := (cancel_mono (Local.Sub.ι _)).1 (by
    rw [Category.assoc, Local.Sub.homOfLE_ι, Local.Sub.homOfLE_ι, Category.id_comp])
  have hgf : g ≫ f = 𝟙 _ := (cancel_mono (Local.Sub.ι _)).1 (by
    rw [Category.assoc, Local.Sub.homOfLE_ι, Local.Sub.homOfLE_ι, Category.id_comp])
  have : IsIso (mapSpace.precomp f Y) :=
    ⟨mapSpace.precomp g Y, by rw [← Canon.mapSpace.precomp_comp, hgf, Canon.mapSpace.precomp_id],
      by rw [← Canon.mapSpace.precomp_comp, hfg, Canon.mapSpace.precomp_id]⟩
  infer_instance

/-- **The based sides are pairs of based short edges.** -/
theorem isIso_sidesEdges :
    IsIso (lift
      (basedShrink Y y cornerBase_le_left CobordismLow.Local.cornerLeft_le ≫
        basedFaceEval Y y cornerBase_le_left _ topEdge_mem_cornerLeft)
      (basedFaceEval Y y cornerBase_le_sides _ rightEdge_mem_sides)) := by
  have := isIso_trace_rightEdge y
  have hT : IsTerminal (basedTrace Y y cornerBase_le_left (topEdge 2 3 (by decide))
      rightEdge_mem_sides) :=
    SSet.stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd _ _)).symm
  have sq := isPullback_basedFaceEval Y y cornerBase_le_left CobordismLow.Local.cornerLeft_le
    (topEdge 2 3 (by decide)) rightEdge_mem_sides (fun g hg ↦ mem_cornerLeft_or_of_sides hg)
    fun a a' e ↦ topEdge_comp_injective (by decide) a a' e
  have : IsIso (lift (basedShrink Y y cornerBase_le_left CobordismLow.Local.cornerLeft_le)
      (basedFaceEval Y y cornerBase_le_sides _ rightEdge_mem_sides)) :=
    ⟨sq.lift (CartesianMonoidalCategory.fst _ _) (CartesianMonoidalCategory.snd _ _)
        (hT.hom_ext _ _),
      sq.hom_ext (by rw [Category.assoc, sq.lift_fst, CartesianMonoidalCategory.lift_fst,
        Category.id_comp]) (by rw [Category.assoc, sq.lift_snd, CartesianMonoidalCategory.lift_snd,
        Category.id_comp]),
      CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, CartesianMonoidalCategory.lift_fst, sq.lift_fst, Category.id_comp])
        (by rw [Category.assoc, CartesianMonoidalCategory.lift_snd, sq.lift_snd,
          Category.id_comp])⟩
  have := isIso_basedLeftEdge Y y
  rw [show lift (basedShrink Y y cornerBase_le_left CobordismLow.Local.cornerLeft_le ≫
        basedFaceEval Y y cornerBase_le_left _ topEdge_mem_cornerLeft)
      (basedFaceEval Y y cornerBase_le_sides _ rightEdge_mem_sides) =
    lift (basedShrink Y y cornerBase_le_left CobordismLow.Local.cornerLeft_le)
      (basedFaceEval Y y cornerBase_le_sides _ rightEdge_mem_sides) ≫
      (basedFaceEval Y y cornerBase_le_left _ topEdge_mem_cornerLeft ⊗ₘ 𝟙 _) by simp]
  infer_instance

/-- Restriction to a smaller shape keeps the evaluations at its faces. -/
theorem basedShrink_basedFaceEval {N : ℕ} {K : Fin N → SimplexCategory} {b s t : Faces K}
    {J : (Fin N → SimplexCategory)ᵒᵖ} (Y : Local.Diagram N) (y : NUpleSimplicialSpace.Obj Y)
    (hbs : b ≤ s) (hst : s ≤ t) (f : op K ⟶ J) (hf : labelledFace f ∈ s) :
    basedShrink Y y hbs hst ≫ basedFaceEval Y y hbs f hf =
      basedFaceEval Y y (hbs.trans hst) f (hst hf) := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)))))
  rw [← Canon.mapSpace.precomp_comp]
  rfl

/-- Two faces of based maps evaluate to a weak equivalence when they do so after restriction to a
smaller shape holding them, one of them after a further restriction. -/
theorem isWeakEquivalence_lift_basedFaceEval {N : ℕ} {K : Fin N → SimplexCategory}
    {b l m t : Faces K} {J J' : (Fin N → SimplexCategory)ᵒᵖ} {Y : Local.Diagram N}
    {y : NUpleSimplicialSpace.Obj Y} {hbl : b ≤ l} {hlm : l ≤ m} {hmt : m ≤ t}
    {f : op K ⟶ J} {hf : labelledFace f ∈ l} {g : op K ⟶ J'} {hg : labelledFace g ∈ m}
    (h : Canon.IsWeakEquivalence (basedShrink Y y (hbl.trans hlm) hmt))
    [IsIso (lift (basedShrink Y y hbl hlm ≫ basedFaceEval Y y hbl f hf)
      (basedFaceEval Y y (hbl.trans hlm) g hg))] :
    Canon.IsWeakEquivalence (lift (basedFaceEval Y y ((hbl.trans hlm).trans hmt) f (hmt (hlm hf)))
      (basedFaceEval Y y ((hbl.trans hlm).trans hmt) g (hmt hg))) :=
  (congrArg Canon.IsWeakEquivalence ((CartesianMonoidalCategory.comp_lift _ _ _).trans
    (congrArg₂ lift ((congrArg (_ ≫ ·) (basedShrink_basedFaceEval Y y hbl hlm f hf)).trans
      (basedShrink_basedFaceEval Y y (hbl.trans hlm) hmt f (hlm hf)))
      (basedShrink_basedFaceEval Y y (hbl.trans hlm) hmt g hg)))).mp
    (h.comp (Canon.IsWeakEquivalence.of_isIso
      (lift (basedShrink Y y hbl hlm ≫ basedFaceEval Y y hbl f hf)
        (basedFaceEval Y y (hbl.trans hlm) g hg))))

include hY in
/-- **Based boundary data are pairs of based short edges.** -/
theorem isWeakEquivalence_basedShortEdges :
    Canon.IsWeakEquivalence (lift
      (basedFaceEval Y y cornerBase_le_boundary _ (Local.cornerSides_le
        (CobordismLow.Local.cornerLeft_le topEdge_mem_cornerLeft)))
      (basedFaceEval Y y cornerBase_le_boundary _ (Local.cornerSides_le rightEdge_mem_sides))) :=
  have := isIso_sidesEdges (Y := Y) y
  isWeakEquivalence_lift_basedFaceEval (hbl := cornerBase_le_left)
    (hlm := CobordismLow.Local.cornerLeft_le) (hf := topEdge_mem_cornerLeft)
    (hg := rightEdge_mem_sides) (isWeakEquivalence_basedShrink_cornerSides hY y)

end TangleGeneral.Values
