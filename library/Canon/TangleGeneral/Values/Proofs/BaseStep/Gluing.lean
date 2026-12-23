import Canon.TangleGeneral.Values.Proofs.BaseStep.Attach
import Canon.TangleGeneral.Values.Proofs.Classes
import Canon.TangleGeneral.Values.Proofs.Pointed.Sides

/-!
# Caps are squares with triangles on top

The corner is its square and the triangle on its top, glued along the long edge.  So a map out of
it is a square with a triangle whose long edge is the target of the square.

## Main definitions

* `TangleGeneral.Values.boxFaces v`: a box with all its faces.

## Main results

* `TangleGeneral.Values.isIso_boxFaceMap`: the shape of a box is the diagram it corepresents.
* `TangleGeneral.Values.isPullback_capBox_capTop`: **maps out of the corner are pairs of a square
  and a triangle.**
* `TangleGeneral.Values.exists_capBox_capTop`
-/

open CategoryTheory Simplicial Opposite Limits
open CobordismLow.Local (pairIndex pairCorner embFace topFace le_topFace)
open CobordismLow.DimensionTwo.DualPart (cellIndex topVertices pairFace_mem_corner)
open HigherCat (NUpleSimplicialSpace)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

section Box

variable {N : ℕ} {K q : Fin N → SimplexCategory}
  (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((K i).len + 1))

/-- A box with all its faces. -/
def boxFaces : Faces K :=
  LowerSet.Iic (embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 q))

/-- The map out of the multi-index to the box. -/
abbrev boxFace : op K ⟶ op q :=
  Quiver.Hom.op (fun i ↦ SimplexCategory.Hom.mk (v i).toOrderHom : q ⟶ K)

/-- The box is one of its faces. -/
theorem boxFace_mem : labelledFace (boxFace v) ∈ boxFaces v := by
  rw [← Category.comp_id (boxFace v), labelledFace_boxMap (v := v) (𝟙 _)]
  exact CobordismLow.Local.embFace_mono _ _ (le_topFace _)

/-- **The shape of a box is the diagram which it corepresents.** -/
theorem isIso_boxFaceMap : IsIso (faceMap (boxFace v) (boxFace_mem v)) := by
  have : ∀ J, IsIso ((faceMap (boxFace v) (boxFace_mem v)).app J) := fun J ↦
    have : ∀ l, IsIso (((faceMap (boxFace v) (boxFace_mem v)).app J).app l) := fun l ↦
      (isIso_iff_bijective _).2 ⟨fun g g' e ↦ boxMap_injective (v := v) (J := J) (l := l)
        (congrArg Subtype.val e :), fun z ↦
          (exists_boxMap_eq (v := v) (l := l) z.1 z.2).imp fun g hg ↦ Subtype.ext hg⟩
    NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- Maps out of the shape of a box are the values at it. -/
theorem isIso_boxEval (Y : Local.Diagram N) :
    IsIso (faceEval (Y := Y) (boxFace v) (boxFace_mem v)) := by
  have := isIso_boxFaceMap v
  have : IsIso (mapSpace.precomp (faceMap (boxFace v) (boxFace_mem v)) Y) :=
    ⟨mapSpace.precomp (inv (faceMap (boxFace v) (boxFace_mem v))) Y, by
      rw [← Canon.mapSpace.precomp_comp, IsIso.inv_hom_id, Canon.mapSpace.precomp_id], by
      rw [← Canon.mapSpace.precomp_comp, IsIso.hom_inv_id, Canon.mapSpace.precomp_id]⟩
  exact inferInstanceAs (IsIso (_ ≫ _))

end Box

/-- The vertices of the square of the corner. -/
def squareVertices :
    ∀ i : Fin 2, Fin ((cellIndex 1 1 i).len + 1) ↪o Fin ((pairIndex i).len + 1) := fun i ↦
  match i with
  | 0 => OrderEmbedding.ofStrictMono (β := Fin 4) (![1, 3] : Fin 2 → Fin 4) fun a b => by
      revert a b; decide
  | 1 => OrderEmbedding.ofStrictMono (β := Fin 3) (![0, 1] : Fin 2 → Fin 3) fun a b => by
      revert a b; decide

/-- The vertices of the long edge on the top of the corner. -/
def longVertices :
    ∀ i : Fin 2, Fin ((cellIndex 1 0 i).len + 1) ↪o Fin ((pairIndex i).len + 1) := fun i ↦
  match i with
  | 0 => OrderEmbedding.ofStrictMono (β := Fin 4) (![1, 3] : Fin 2 → Fin 4) fun a b => by
      revert a b; decide
  | 1 => OrderEmbedding.ofStrictMono (β := Fin 3) (fun _ : Fin 1 => (1 : Fin 3)) fun a b => by
      revert a b; decide

/-- The sets of vertices of the square of the corner. -/
theorem map_squareVertices :
    (Finset.univ : Finset (Fin 2)).map (squareVertices 0).toEmbedding = ({1, 3} : Finset (Fin 4)) ∧
      (Finset.univ : Finset (Fin 2)).map (squareVertices 1).toEmbedding =
        ({0, 1} : Finset (Fin 3)) :=
  ⟨rfl, rfl⟩

/-- The square and the triangle on the top lie in the corner. -/
theorem boxFaces_sup_le : boxFaces squareVertices ⊔ boxFaces topVertices ≤ pairCorner :=
  sup_le (fun _ h ↦ pairCorner.lower h
    ⟨⟨map_squareVertices.1.le.trans (by decide : ({1, 3} : Finset (Fin 4)) ⊆ {1, 2, 3}),
      map_squareVertices.2.le⟩, fun h' ↦ (by decide : ¬({2} : Finset (Fin 4)) ⊆ {1, 3})
        (h'.2.1.trans map_squareVertices.1.le)⟩)
    fun _ h ↦ pairCorner.lower h (CobordismLow.Local.cornerBoundary_le
      CobordismLow.DimensionTwo.DualPart.topVertices_mem_cornerBoundary)

/-- A face with the label of the corner is one of the square or of the triangle. -/
theorem labelledFace_mem_boxFaces_sup {J : (Fin 2 → SimplexCategory)ᵒᵖ} {f : op pairIndex ⟶ J}
    (hf : labelledFace f ∈ pairCorner) :
    labelledFace f ∈ boxFaces squareVertices ⊔ boxFaces topVertices := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := hf
  by_cases hx : (0 : Fin 3) ∈ (labelledFace f).1 1
  · refine Or.inl (Prod.le_def.2 ⟨fun i x hi ↦ ?_, fun β _ ↦
      Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩)
    match i, x, hi with
    | 0, x, hi =>
      refine map_squareVertices.1.ge ((by decide : ∀ x : Fin 4, x ∈ ({1, 2, 3} : Finset (Fin 4)) →
        x ≠ 2 → x ∈ ({1, 3} : Finset (Fin 4))) x (h0 hi) fun e ↦ ?_)
      exact h2 ⟨zero_mem_labelledFace f, Finset.singleton_subset_iff.2 (e ▸ hi),
        Finset.singleton_subset_iff.2 hx⟩
    | 1, x, hi => exact map_squareVertices.2.ge (h1 hi)
  · refine Or.inr (Prod.le_def.2 ⟨fun i x hi ↦ ?_, fun β _ ↦
      Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩)
    match i, x, hi with
    | 0, x, hi =>
      exact (by decide : ({1, 2, 3} : Finset (Fin 4)) ⊆ {1, 2, 3}) (h0 hi)
    | 1, x, hi =>
      exact (by decide : ∀ x : Fin 3, x ∈ ({0, 1} : Finset (Fin 3)) → x ≠ 0 →
        x ∈ ({1} : Finset (Fin 3))) x (h1 hi) fun e ↦ hx (e ▸ hi)

/-- The corner is its square and the triangle on its top, as shapes. -/
theorem isIso_shapeMap_boxFaces_sup : IsIso (shapeMap boxFaces_sup_le) := by
  have : ∀ J, IsIso ((shapeMap boxFaces_sup_le).app J) := fun J ↦
    have : ∀ l, IsIso (((shapeMap boxFaces_sup_le).app J).app l) := fun l ↦
      (isIso_iff_bijective _).2 ⟨fun x y e ↦ Subtype.ext (congrArg Subtype.val e :),
        fun z ↦ ⟨⟨z.1, labelledFace_mem_boxFaces_sup z.2⟩, rfl⟩⟩
    NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The square and the triangle meet in the long edge. -/
theorem boxFaces_inf :
    boxFaces squareVertices ⊓ boxFaces topVertices = boxFaces longVertices := by
  have hl : ∀ i, ((embFace longVertices (Function.Embedding.refl (Fin 1))
      (topFace 1 (cellIndex 1 0))).1 i) =
      (embFace squareVertices (Function.Embedding.refl (Fin 1))
        (topFace 1 (cellIndex 1 1))).1 i ∩
      (embFace topVertices (Function.Embedding.refl (Fin 1)) (topFace 1 (cellIndex 2 0))).1 i :=
    fun i ↦ match i with
    | 0 => rfl
    | 1 => rfl
  refine le_antisymm (fun G h ↦ ?_) fun G h ↦ ?_
  · have h₁ := Prod.le_def.1 (h.1 : G ≤ _)
    have h₂ := Prod.le_def.1 (h.2 : G ≤ _)
    exact Prod.le_def.2 ⟨fun i x hx ↦ by
      rw [hl]
      exact Finset.mem_inter.2 ⟨h₁.1 i hx, h₂.1 i hx⟩, h₁.2⟩
  · have h' := Prod.le_def.1 (h : G ≤ _)
    exact ⟨Prod.le_def.2 ⟨fun i x hx ↦ (Finset.mem_inter.1 ((hl i).le (h'.1 i hx))).1, h'.2⟩,
      Prod.le_def.2 ⟨fun i x hx ↦ (Finset.mem_inter.1 ((hl i).le (h'.1 i hx))).2, h'.2⟩⟩

/-- Maps out of the shape of a box, given by another expression, are the values at it. -/
theorem isIso_boxEval_of_eq {N : ℕ} {K q : Fin N → SimplexCategory}
    (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((K i).len + 1)) {s : Faces K} (hs : s = boxFaces v)
    (h : labelledFace (boxFace v) ∈ s) (Y : Local.Diagram N) :
    IsIso (faceEval (Y := Y) (boxFace v) h) := by
  subst hs
  exact isIso_boxEval v Y

/-- The square of the corner as a pair of simplices. -/
theorem boxFace_squareVertices : boxFace squareVertices =
    pairMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.δ (2 : Fin 3)) :=
  Quiver.Hom.unop_inj (funext fun i ↦ match i with
    | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))
    | 1 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl)))

/-- The triangle on the top of the corner as a pair of simplices. -/
theorem boxFace_topVertices : boxFace topVertices =
    pairMap (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) :=
  Quiver.Hom.unop_inj (funext fun i ↦ match i with
    | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))
    | 1 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x; rfl)))

/-- The long edge as a pair of simplices, the target of the square. -/
theorem boxFace_longVertices : boxFace longVertices =
    pairMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (2 : Fin 3)) :=
  Quiver.Hom.unop_inj (funext fun i ↦ match i with
    | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))
    | 1 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x; rfl)))

/-- The long edge as a pair of simplices, the long side of the triangle. -/
theorem boxFace_longVertices' : boxFace longVertices =
    pairMap (SimplexCategory.δ (1 : Fin 3) ≫
        SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) :=
  Quiver.Hom.unop_inj (funext fun i ↦ match i with
    | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))
    | 1 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x; rfl)))

/-- **Maps out of the corner are pairs of a square and a triangle**, the target of the square
being the long side of the triangle. -/
theorem isPullback_capBox_capTop (Y : Local.Diagram 2) :
    IsPullback
      (faceEval (Y := Y) (s := pairCorner)
        (pairMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
          (SimplexCategory.δ (2 : Fin 3)))
        (pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide))))
      (faceEval (Y := Y) (s := pairCorner)
        (pairMap (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1))
        (pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide))))
      ((NUpleSimplicialSpace.cells 1 Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
      (((NUpleSimplicialSpace.cells 1 Y).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌)) := by
  have sq := Canon.mapSpace.isPullback_precomp
    (isPushout_shape_sup (boxFaces squareVertices) (boxFaces topVertices)) Y
  have := isIso_boxEval squareVertices Y
  have := isIso_boxEval topVertices Y
  have hmem : labelledFace (boxFace longVertices) ∈
      boxFaces squareVertices ⊓ boxFaces topVertices := boxFaces_inf.ge (boxFace_mem _)
  have hlong := isIso_boxEval_of_eq longVertices boxFaces_inf hmem Y
  have := isIso_shapeMap_boxFaces_sup
  have : IsIso (mapSpace.precomp (shapeMap boxFaces_sup_le) Y) :=
    ⟨mapSpace.precomp (inv (shapeMap boxFaces_sup_le)) Y, by
      rw [← Canon.mapSpace.precomp_comp, IsIso.inv_hom_id, Canon.mapSpace.precomp_id], by
      rw [← Canon.mapSpace.precomp_comp, IsIso.hom_inv_id, Canon.mapSpace.precomp_id]⟩
  refine sq.of_iso (asIso (mapSpace.precomp (shapeMap boxFaces_sup_le) Y)).symm
    (asIso (faceEval (Y := Y) (boxFace squareVertices) (boxFace_mem squareVertices)))
    (asIso (faceEval (Y := Y) (boxFace topVertices) (boxFace_mem topVertices)))
    (@asIso _ _ _ _ (faceEval (Y := Y) (boxFace longVertices) hmem) hlong) ?_ ?_ ?_ ?_
  · rw [Iso.symm_hom, asIso_inv, asIso_hom, IsIso.eq_inv_comp, ← Category.assoc,
      ← Canon.mapSpace.precomp_comp]
    exact (precomp_shapeMap_faceEval (le_sup_left.trans boxFaces_sup_le) _
      (boxFace_mem squareVertices)).trans (faceEval_congr boxFace_squareVertices)
  · rw [Iso.symm_hom, asIso_inv, asIso_hom, IsIso.eq_inv_comp, ← Category.assoc,
      ← Canon.mapSpace.precomp_comp]
    exact (precomp_shapeMap_faceEval (le_sup_right.trans boxFaces_sup_le) _
      (boxFace_mem topVertices)).trans (faceEval_congr boxFace_topVertices)
  · change _ ≫ faceEval _ hmem = faceEval _ _ ≫ _
    rw [precomp_shapeMap_faceEval,
      faceEval_congr (h' := boxFace_squareVertices ▸ boxFace_mem squareVertices)
        boxFace_squareVertices]
    exact (faceEval_congr boxFace_longVertices).trans
      (pairEval_snd _ _ _ _ (boxFace_longVertices ▸ hmem.1)).symm
  · change _ ≫ faceEval _ hmem = faceEval _ _ ≫ _
    rw [precomp_shapeMap_faceEval,
      faceEval_congr (h' := boxFace_topVertices ▸ boxFace_mem topVertices) boxFace_topVertices]
    exact (faceEval_congr boxFace_longVertices').trans
      (pairEval_fst _ _ _ _ (boxFace_longVertices' ▸ hmem.2)).symm

/-- A square and a triangle whose long side is the target of the square are the square and the
triangle of a map out of the corner. -/
theorem exists_capBox_capTop {Y : Local.Diagram 2}
    (σ : (((NUpleSimplicialSpace.cells 1 Y) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (τ : HigherCat.Bridge.levelPoint (NUpleSimplicialSpace.cells 1 Y) 2)
    (h : ((NUpleSimplicialSpace.cells 1 Y _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) σ =
      (((NUpleSimplicialSpace.cells 1 Y).map (SimplexCategory.δ (1 : Fin 3)).op).app
        (op ⦋0⦌)).app (op ⦋0⦌) τ) :
    ∃ v : (mapSpace (shape pairCorner).toDiagram Y) _⦋0⦌, capBox v = σ ∧ capTop v = τ := by
  obtain ⟨v, h₁, h₂⟩ := Types.exists_of_isPullback
    ((isPullback_capBox_capTop Y).map ((evaluation _ _).obj (op ⦋0⦌))) σ τ h
  exact ⟨v, (faceEval_app_zero _ _ v).symm.trans h₁, (faceEval_app_zero _ _ v).symm.trans h₂⟩

end TangleGeneral.Values

end
