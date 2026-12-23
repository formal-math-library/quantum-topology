import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CutGrid
import Canon.TangleGeneral.Values.Proofs.Exports.Classes

/-!
# The old data of an aligned turn in two colours

Away from the box of the minimum, the old data of a configuration at an aligned turn are the two
cut rows in two colours: on no such face does an end change within its box.

## Main definitions

* `TangleGeneral.DimensionOne.gridOldFaces`: the old faces without the box of the minimum.
* `TangleGeneral.DimensionOne.oldToGrid j`: these over the cube, as selections of the grid.

## Main results

* `TangleGeneral.DimensionOne.isGridIndex_cubePairIndex`: the index of the configuration.
-/

open CategoryTheory Simplicial Opposite InfinityCat HigherBord HigherTangle
open CobordismLow.Local (pairIndex pairRegion pairOld avoiding)
open CobordismGeneral.Generation (prefixIndex cubePairIndex lastFace cubeWith cubeWith_mono
  cubeEnds cubeOld)
open TangleGeneral.Values (Faces shape shapeMap labelledFace)

noncomputable section

namespace TangleGeneral.DimensionOne

section Prefix

variable {p : Fin 2 → SimplexCategory} {r : ℕ}

/-- The lengths of an index with a cube in front. -/
theorem len_prefixIndex (j : ℕ) (i : Fin (j + 2)) :
    (prefixIndex j p i).len =
      if (i : ℕ) < j then 1 else if (i : ℕ) = j then (p 0).len else (p 1).len := by
  induction j with
  | zero => fin_cases i <;> rfl
  | succ j ih =>
    induction i using Fin.cases with
    | zero => exact (if_pos (Nat.succ_pos j)).symm
    | succ i =>
      refine (ih i).trans ?_
      simp only [Fin.val_succ, add_lt_add_iff_right, add_left_inj]

/-- The vertices of the last two directions are those of the last part of a face. -/
theorem exists_mem_lastFace (j : ℕ) (G : CobordismLow.Local.Face r (prefixIndex j p))
    (i : Fin (j + 2)) (e : Fin 2) (h : (i : ℕ) = j + e) (x : Fin ((prefixIndex j p i).len + 1))
    (hx : x ∈ G.1 i) : ∃ y ∈ (lastFace j G).1 e, (y : ℕ) = x := by
  induction j with
  | zero =>
    obtain rfl : i = e := Fin.ext (h.trans (Nat.zero_add _))
    exact ⟨x, hx, rfl⟩
  | succ j ih =>
    induction i using Fin.cases with
    | zero => simp at h; omega
    | succ i => exact ih (fun i ↦ G.1 i.succ, G.2) i (by simp at h; omega) x hx

/-- A face which misses an end of the cube misses a vertex of one of its directions. -/
theorem exists_notMem_of_mem_cubeEnds {j : ℕ} {G : CobordismLow.Local.Face r (prefixIndex j p)}
    (h : G ∈ cubeEnds j p) : ∃ i : Fin (j + 2), (i : ℕ) < j ∧
      ((∀ x ∈ G.1 i, (x : ℕ) ≠ 0) ∨ ∀ x ∈ G.1 i, (x : ℕ) ≠ 1) := by
  induction j with
  | zero => exact absurd h id
  | succ j ih =>
    rcases h with h | h
    · refine ⟨0, Nat.succ_pos j, ?_⟩
      rcases not_and_or.1 h with h | h
      · exact Or.inl fun x hx e ↦ h ((show x = 0 from Fin.ext e) ▸ hx)
      · exact Or.inr fun x hx e ↦ h ((show x = 1 from Fin.ext e) ▸ hx)
    · obtain ⟨i, hi, h⟩ := ih h
      exact ⟨i.succ, Nat.succ_lt_succ hi, h⟩

end Prefix

variable (j : ℕ)

/-- **The index of the configuration has the lengths of the cut rows.** -/
theorem isGridIndex_cubePairIndex : IsGridIndex (j := j) (cubePairIndex j) :=
  fun i ↦ len_prefixIndex (p := pairIndex) j i

/-- The old faces without the long face of the lower row. -/
abbrev gridCellFaces : Faces pairIndex :=
  pairOld ⊓ avoiding (k := pairIndex) ({0, 3} : Finset (Fin 4)) ({0, 1} : Finset (Fin 3))

/-- The old faces without the box of the minimum. -/
abbrev gridOldFaces : Faces pairIndex :=
  gridCellFaces ⊓ avoiding (k := pairIndex) ({1, 3} : Finset (Fin 4)) ({0, 1} : Finset (Fin 3))

/-- These over the cube, with the ends of the cube. -/
abbrev cubeGridOld : Faces (cubePairIndex j) :=
  cubeWith j pairRegion gridOldFaces

/-- They are old data. -/
theorem cubeGridOld_le : cubeGridOld j ≤ cubeOld j :=
  cubeWith_mono j (inf_le_left.trans inf_le_left)

/-- An end of the axis lies between the cuts around its gap. -/
theorem gridPlace_between (e : Fin 3) :
    gridRight e.castSucc < gridPlace e ∧ gridPlace e < gridLeft e.succ := by
  fin_cases e <;> simp [gridRight, gridLeft, gridPlace] <;> norm_num

/-- An end in the box of the vertices of a face has its gap between them. -/
theorem bounds_of_inBox {K : Fin (j + 1 + (0 + 1)) → SimplexCategory}
    (g : K ⟶ cubePairIndex j) {e : Fin 3} (he : InBox g e) :
    ((g (cutAxis j).castSucc).toOrderHom 0 : ℕ) ≤ e ∧
      (e : ℕ) < (g (cutAxis j).castSucc).toOrderHom (Fin.last _) := by
  obtain ⟨h₁, h₂⟩ := he (cutAxis j)
  simp only [gridBox, gridCurve, if_true, IntSimplex.reindex, gridIntervals] at h₁ h₂
  obtain ⟨hb, ha⟩ := gridPlace_between e
  constructor <;> by_contra hn
  · refine (ha.trans_le (gridCuts_spec.2.1 ?_)).not_gt h₁
    simp only [Fin.le_def, clampFour, Fin.val_succ]
    have := e.isLt
    omega
  · refine (lt_of_le_of_lt (gridCuts_spec.2.2 ?_) hb).not_gt h₂
    simp only [Fin.le_def, clampFour, Fin.val_castSucc]
    omega

/-- An end in the box has both ends of the other directions. -/
theorem ends_of_inBox {K : Fin (j + 1 + (0 + 1)) → SimplexCategory}
    (g : K ⟶ cubePairIndex j) {e : Fin 3} (he : InBox g e) (i : Fin (j + 1 + 0))
    (hi : (i : ℕ) < j) :
    ((g i.castSucc).toOrderHom 0 : ℕ) = 0 ∧
      ((g i.castSucc).toOrderHom (Fin.last _) : ℕ) = 1 := by
  obtain ⟨h₁, h₂⟩ := he i
  have hne : i ≠ cutAxis j := fun h ↦ hi.ne (congrArg Fin.val h)
  simp only [gridBox, gridCurve, if_neg hne, IntSimplex.reindex, standardIntervals] at h₁ h₂
  have hlen : (cubePairIndex j i.castSucc).len = 1 := by
    rw [isGridIndex_cubePairIndex j]
    simp [hi]
  have b₀ := ((g i.castSucc).toOrderHom 0).isLt
  have b₁ := ((g i.castSucc).toOrderHom (Fin.last _)).isLt
  generalize hx : ((g i.castSucc).toOrderHom 0 : ℕ) = x at h₁ b₀
  generalize hy : ((g i.castSucc).toOrderHom (Fin.last _) : ℕ) = y at h₂ b₁
  rw [hlen] at b₀ b₁
  interval_cases x <;> interval_cases y <;> norm_num at *

/-- The cuts and times at which an end of the old data without the box of the minimum would
change. -/
theorem gridSide_dichotomy : ∀ (e : Fin 3) (A : Finset (Fin 4)) (B : Finset (Fin 3)),
    (∃ a ∈ A, (a : ℕ) ≤ e) → (∃ a ∈ A, (e : ℕ) < a) →
    (∀ s ∈ ([({2}, {0, 1}), ({2}, {0, 2}), ({1}, {1, 2}), ({1}, {0, 2}), ({0, 3}, {1, 2}),
        ({0, 3}, {0, 2}), ({0, 2}, {1, 2}), ({1, 3}, {0, 1}), ({0, 3}, {0, 1})] :
        List (Finset (Fin 4) × Finset (Fin 3))), ¬(s.1 ⊆ A ∧ s.2 ⊆ B)) →
    (∀ b ∈ B, ![(b : ℕ) ≤ 1, (b : ℕ) = 1, 1 ≤ (b : ℕ)] e) ∨
      ∀ b ∈ B, ¬ ![(b : ℕ) ≤ 1, (b : ℕ) = 1, 1 ≤ (b : ℕ)] e := by
  intro e A B
  fin_cases e <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val] <;> apply of_decide_eq_true <;> revert A B <;>
    decide +kernel

/-- **On the old faces without the box of the minimum no end changes within its box.** -/
theorem cubeGridOld_le_gridPart :
    shape (cubeGridOld j) ≤ gridPart (j := j) (cubePairIndex j) true := by
  intro K L f hf e he
  obtain ⟨hreg, hold⟩ := hf
  rcases hold with hold | hends
  · have hax : ∀ x, ∃ y ∈ (lastFace j (labelledFace f)).1 0,
        (y : ℕ) = (f.unop (cutAxis j).castSucc).toOrderHom x := fun x ↦
      exists_mem_lastFace j _ (cutAxis j).castSucc 0 rfl _
        (Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩)
    have htime : ∀ x, ∃ y ∈ (lastFace j (labelledFace f)).1 1,
        (y : ℕ) = (f.unop (Fin.last (j + 1))).toOrderHom x := fun x ↦
      exists_mem_lastFace j _ (Fin.last (j + 1)) 1 rfl _
        (Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩)
    have hl : (0 : Fin 1) ∈ (lastFace j (labelledFace f)).2 := by
      rw [CobordismGeneral.Generation.lastFace_snd]
      exact CobordismLow.Local.mem_labels.2 (fun h ↦ Fin.succ_ne_zero (0 : Fin 1) h)
    obtain ⟨b₀, b₁⟩ := bounds_of_inBox j f.unop he
    obtain ⟨y₀, hy₀, ey₀⟩ := hax 0
    obtain ⟨y₁, hy₁, ey₁⟩ := hax (Fin.last _)
    obtain ⟨⟨⟨⟨⟨hc₁, hc₂⟩, ho⟩, hg₂⟩, hg₁⟩, hr⟩ := And.intro hold hreg
    rcases gridSide_dichotomy e _ _ ⟨y₀, hy₀, ey₀ ▸ b₀⟩ ⟨y₁, hy₁, ey₁ ▸ b₁⟩
      (List.forall_mem_cons.2 ⟨fun h ↦ hr.1.1.1 ⟨hl, h⟩,
      List.forall_mem_cons.2 ⟨fun h ↦ hr.1.1.2 ⟨hl, h⟩,
      List.forall_mem_cons.2 ⟨fun h ↦ hr.1.2 ⟨hl, h⟩,
      List.forall_mem_cons.2 ⟨fun h ↦ hr.2 ⟨hl, h⟩,
      List.forall_mem_cons.2 ⟨fun h ↦ hc₁.2 ⟨hl, h⟩,
      List.forall_mem_cons.2 ⟨fun h ↦ hc₂ ⟨hl, h⟩,
      List.forall_mem_cons.2 ⟨fun h ↦ ho ⟨hl, h⟩,
      List.forall_mem_cons.2 ⟨fun h ↦ hg₁ ⟨hl, h⟩,
      List.forall_mem_cons.2 ⟨fun h ↦ hg₂ ⟨hl, h⟩, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩) with h | h
    · refine Or.inl fun x ↦ ?_
      obtain ⟨y, hy, ey⟩ := htime x
      rw [gridSide, cond_true, ← ey]
      exact h y hy
    · refine Or.inr fun x ↦ ?_
      obtain ⟨y, hy, ey⟩ := htime x
      rw [gridSide, cond_true, ← ey]
      exact h y hy
  · exfalso
    obtain ⟨i, hi, h⟩ := exists_notMem_of_mem_cubeEnds hends
    obtain ⟨e₀, e₁⟩ := ends_of_inBox j f.unop he ⟨i, by omega⟩ hi
    rcases h with h | h
    · exact h _ (Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩) e₀
    · exact h _ (Finset.mem_image.2 ⟨Fin.last _, Finset.mem_univ _, rfl⟩) e₁

/-- **The old data without the box of the minimum, as selections of the grid.** -/
def oldToGrid :
    (shape (cubeGridOld j)).toDiagram ⟶ (gridPart (j := j) (cubePairIndex j) true).toDiagram :=
  Local.Sub.homOfLE (cubeGridOld_le_gridPart j)

end TangleGeneral.DimensionOne
