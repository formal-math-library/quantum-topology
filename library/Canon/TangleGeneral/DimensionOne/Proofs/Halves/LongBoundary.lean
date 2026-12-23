import Canon.TangleGeneral.DimensionOne.Proofs.Halves.GridOuter
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.LongRow

/-!
# The long cell outside the interiors of its halves, in the old data

Outside the interiors of the halves the long cell misses an end of the cube or of the axis, or
stays at one time.  So in a configuration of either chirality it lies in the old faces without
the box of the minimum, and there it is the grid of the cuts.

## Main definitions

* `TangleGeneral.DimensionOne.halvesToGridOld j`, `halvesToGridMirrorOld j`: this part of the long
  cell in those faces.

## Main results

* `TangleGeneral.DimensionOne.halvesToGridOld_ι`, `halvesToGridMirrorOld_ι`: it is the long cell.
* `TangleGeneral.DimensionOne.halvesToGridOld_oldToGrid`,
  `halvesToGridMirrorOld_mirrorOldToGrid`: **as selections of the grid it is the stretched long
  cell.**
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (Face embFace)
open CobordismGeneral.Generation (prefixIndex prefixVertices cubeEnds lastFace cubeWith_le
  cubeOld_le cubeCell_le)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Local (Sub)
open TangleGeneral.Values (shape shapeMap labelledFace boxMap)

noncomputable section

namespace TangleGeneral.DimensionOne

section Cube

variable {p : Fin 2 → SimplexCategory} {r : ℕ}

/-- A face which misses a vertex of a direction of the cube misses an end of the cube. -/
theorem mem_cubeEnds_of_notMem {j : ℕ} {G : Face r (prefixIndex j p)} {i : Fin (j + 2)}
    (hi : (i : ℕ) < j) {c : ℕ} (hc : c < 2) (h : ∀ x ∈ G.1 i, (x : ℕ) ≠ c) :
    G ∈ cubeEnds j p := by
  induction j with
  | zero => omega
  | succ j ih =>
    induction i using Fin.cases with
    | zero =>
      refine Or.inl fun e ↦ ?_
      interval_cases c
      exacts [h _ e.1 rfl, h _ e.2 rfl]
    | succ i => exact Or.inr (ih (i := i) (by simpa using hi) h)

/-- A vertex of the last part of a face is one of the face in that direction. -/
theorem exists_mem_of_lastFace {j : ℕ} {G : Face r (prefixIndex j p)} {e : Fin 2}
    {y : Fin ((p e).len + 1)} (hy : y ∈ (lastFace j G).1 e) :
    ∃ i : Fin (j + 2), (i : ℕ) = j + e ∧ ∃ x ∈ G.1 i, (x : ℕ) = y := by
  induction j with
  | zero => exact ⟨e, (Nat.zero_add _).symm, y, hy, rfl⟩
  | succ j ih =>
    obtain ⟨i, hi, x, hx, h⟩ := ih (G := (fun i ↦ G.1 i.succ, G.2)) hy
    exact ⟨i.succ, by simp; omega, x, hx, h⟩

end Cube

variable (j : ℕ) {K : (Fin (j + 1 + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {g : ((representable.{0} (longCell (j + 1))).obj K).obj L}

/-- The triangle over the cube stretches the axis over the three cuts. -/
theorem val_triangle (g : ((representable.{0} (longCell (j + 1))).obj K).obj L) (i : Fin (j + 2))
    (x : Fin ((K.unop i).len + 1)) :
    (prefixVertices j CobordismLow.Local.triangleVertices i
        ((((longToTriangle j).app K).app L g).unop i |>.toOrderHom x) : ℕ) =
      ((g.down i).toOrderHom x : ℕ) * gridFactor i := by
  refine (val_prefixVertices CobordismLow.Local.triangleVertices
    (f := ![fun x ↦ 3 * x, fun x ↦ x]) (fun e y ↦ by fin_cases e <;> fin_cases y <;> rfl)
    j i _).trans ?_
  have e₁ : ((((longToTriangle j).app K).app L g).unop i |>.toOrderHom x : ℕ) =
      ((g.down i).toOrderHom x : ℕ) :=
    val_eqToHom_rowIndex j (longCell_eq_prefixIndex j) i _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e₁, gridFactor]
  split_ifs <;> omega

/-- Outside the interiors of the halves the long cell misses an end of the cube or is not a whole
interval of a time. -/
theorem longToTriangle_mem_or (hg : (halvesBoundary (j + 1)).Mem g) :
    ¬((Finset.univ : Finset (Fin 2)) ⊆
          (lastFace j (labelledFace (((longToTriangle j).app K).app L g))).1 0 ∧
        2 ≤ ((lastFace j (labelledFace (((longToTriangle j).app K).app L g))).1 1).card) ∨
      labelledFace (((longToTriangle j).app K).app L g) ∈ cubeEnds j ![⦋1⦌, ⦋2⦌] := by
  have hG : ∀ i, ∀ x ∈ (labelledFace (((longToTriangle j).app K).app L g)).1 i,
      ∃ y, ((g.down i).toOrderHom y : ℕ) = x := by
    intro i x hx
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hx
    exact ⟨y, (val_eqToHom_rowIndex j (longCell_eq_prefixIndex j) i _).symm.trans
      (congrArg Fin.val hy)⟩
  rcases hg with ⟨i, hi⟩ | ht
  · simp only [Function.Surjective, not_forall, not_exists] at hi
    obtain ⟨c, hc⟩ := hi
    have hl := len_longCell_castSucc (j + 1) i
    have hc₂ : (c : ℕ) < 2 := by omega
    have hm : ∀ x ∈ (labelledFace (((longToTriangle j).app K).app L g)).1 i.castSucc,
        (x : ℕ) ≠ c := fun x hx e ↦ by
      obtain ⟨y, hy⟩ := hG _ x hx
      exact hc y (Fin.ext (hy.trans e))
    by_cases h : (i : ℕ) < j
    · exact Or.inr (mem_cubeEnds_of_notMem h hc₂ hm)
    · refine Or.inl fun ⟨h₀, _⟩ ↦ ?_
      have hmem : (⟨c, hc₂⟩ : Fin 2) ∈
          (lastFace j (labelledFace (((longToTriangle j).app K).app L g))).1 0 :=
        h₀ (Finset.mem_univ _)
      obtain ⟨i', hi', x, hx, e⟩ := exists_mem_of_lastFace hmem
      obtain rfl : i' = i.castSucc := Fin.ext (by simp at hi' ⊢; omega)
      exact hm x hx e
  · refine Or.inl fun ⟨_, h₁⟩ ↦ ?_
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.1 h₁
    obtain ⟨i, hi, x, hx, ex⟩ := exists_mem_of_lastFace ha
    obtain ⟨i', hi', x', hx', ex'⟩ := exists_mem_of_lastFace hb
    obtain rfl : i = Fin.last (j + 1) := Fin.ext (by simp at hi ⊢; omega)
    obtain rfl : i' = Fin.last (j + 1) := Fin.ext (by simp at hi' ⊢; omega)
    obtain ⟨y, hy⟩ := hG _ x hx
    obtain ⟨y', hy'⟩ := hG _ x' hx'
    exact hne (Fin.ext (ex.symm.trans (hy.symm.trans
      ((congrArg Fin.val (ht y y')).trans (hy'.trans ex')))))

/-- The triangle over the long box in old faces, outside the interiors of the halves. -/
theorem embFace_triangle_mem {s : Values.Faces CobordismLow.Local.pairIndex}
    (hs : ∀ F : Face 1 CobordismLow.Local.pairIndex, F.1 0 ⊆ ({0, 3} : Finset (Fin 4)) →
      ¬(0 ∈ F.2 ∧ ({0, 3} : Finset (Fin 4)) ⊆ F.1 0 ∧ 2 ≤ (F.1 1).card) → F ∈ s)
    {t : Values.Faces CobordismLow.Local.pairIndex}
    (ht : ∀ G, embFace CobordismLow.Local.triangleVertices (Function.Embedding.refl (Fin 1)) G ∈ t)
    (hg : (halvesBoundary (j + 1)).Mem g) :
    embFace (prefixVertices j CobordismLow.Local.triangleVertices)
      (Function.Embedding.refl (Fin 1)) (labelledFace (((longToTriangle j).app K).app L g)) ∈
        CobordismGeneral.Generation.cubeWith j t s := by
  rw [CobordismGeneral.Generation.mem_cubeWith, CobordismGeneral.Generation.lastFace_embFace,
    CobordismGeneral.Generation.embFace_mem_cubeEnds]
  refine ⟨ht _, (longToTriangle_mem_or j hg).imp_left fun h ↦ hs _ ?_ fun ⟨_, h₀, h₁⟩ ↦
    h ⟨?_, ?_⟩⟩
  · have h₀ : Finset.univ.map (CobordismLow.Local.triangleVertices 0).toEmbedding =
        ({0, 3} : Finset (Fin 4)) := rfl
    exact (Finset.map_subset_map.2 (Finset.subset_univ _)).trans h₀.subset
  · have e : Finset.univ.map (CobordismLow.Local.triangleVertices 0).toEmbedding =
        ({0, 3} : Finset (Fin 4)) := rfl
    exact Finset.map_subset_map.1 (e.subset.trans h₀)
  · exact (Finset.card_map _).symm.trans_ge h₁

/-- The long cell outside the interiors of the halves, away from the box of the minimum. -/
def halvesToGridOld :
    (halvesBoundary (j + 1)).toDiagram ⟶ (shape (cubeGridOld j)).toDiagram :=
  Sub.lift ((halvesBoundary (j + 1)).ι ≫ longToTriangle j ≫
      boxMap (prefixVertices j CobordismLow.Local.triangleVertices)) (shape (cubeGridOld j))
    fun {K _} z ↦ (congrArg (· ∈ cubeGridOld j) (Values.labelledFace_boxMap
      (v := prefixVertices j CobordismLow.Local.triangleVertices) (J := K) _)).mpr
      (embFace_triangle_mem j (fun _ ↦ mem_gridOldFaces) triangleVertices_mem z.2)

/-- It is the long cell. -/
theorem halvesToGridOld_ι :
    halvesToGridOld j ≫
        shapeMap (((cubeGridOld_le j).trans (cubeOld_le j)).trans (cubeCell_le j)) =
      (halvesBoundary (j + 1)).ι ≫ longToRegion j :=
  rfl

/-- **As selections of the grid it is the stretched long cell.** -/
theorem halvesToGridOld_oldToGrid :
    halvesToGridOld j ≫ oldToGrid j =
      halvesToGrid (isGridIndex_cubePairIndex j) (r := true) := by
  refine diagram_hom_ext fun K L z ↦ Subtype.ext (Quiver.Hom.unop_inj (funext fun i ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ Fin.ext ?_))))
  exact val_triangle j z.1 i x

/-- The long cell outside the interiors of the halves, away from the mirrored box of the
minimum. -/
def halvesToGridMirrorOld :
    (halvesBoundary (j + 1)).toDiagram ⟶ (shape (cubeGridMirrorOld j)).toDiagram :=
  Sub.lift ((halvesBoundary (j + 1)).ι ≫ longToTriangle j ≫
      boxMap (prefixVertices j CobordismLow.Local.triangleVertices)) (shape (cubeGridMirrorOld j))
    fun {K _} z ↦ (congrArg (· ∈ cubeGridMirrorOld j) (Values.labelledFace_boxMap
      (v := prefixVertices j CobordismLow.Local.triangleVertices) (J := K) _)).mpr
      (embFace_triangle_mem j (fun _ ↦ mem_reflectFaces_gridOldFaces) triangleVertices_mem_mirror
        z.2)

/-- It is the long cell. -/
theorem halvesToGridMirrorOld_ι :
    halvesToGridMirrorOld j ≫ shapeMap (cubeWith_le j mirrorRegion _) =
      (halvesBoundary (j + 1)).ι ≫ longToMirrorRegion j :=
  rfl

/-- **As selections of the grid it is the stretched long cell.** -/
theorem halvesToGridMirrorOld_mirrorOldToGrid :
    halvesToGridMirrorOld j ≫ mirrorOldToGrid j =
      halvesToGrid (isGridIndex_cubePairIndex j) (r := false) := by
  refine diagram_hom_ext fun K L z ↦ Subtype.ext (Quiver.Hom.unop_inj (funext fun i ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ Fin.ext ?_))))
  exact val_triangle j z.1 i x

end TangleGeneral.DimensionOne
