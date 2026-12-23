/-
Tests for addable and removable boxes.
-/
import Canon.Published2.YoungDiagram.Addable

/-!
# Tests for addable and removable boxes

Both kinds of boxes in terms of the lengths of the rows, that adding and removing a box undo each
other, that two addable boxes have different contents, and the boxes of the empty diagram and of the
hook with three boxes.
-/

namespace Published2.YoungDiagram.AddableSanity

variable {μ ν : YoungDiagram} {i j : ℕ}

/-- The addable boxes follow the last box of a row that is shorter than the row above it. -/
theorem isAddable_iff : IsAddable μ (i, j) ↔
    j = μ.rowLen i ∧ (i = 0 ∨ μ.rowLen i < μ.rowLen (i - 1)) := by
  rw [IsAddable, YoungDiagram.mem_iff_lt_rowLen, not_lt]
  constructor
  · rintro ⟨h, hl⟩
    have h1 : j = μ.rowLen i := by
      by_contra hj
      have := hl (a := (i, j)) (b := (i, j - 1)) ⟨le_rfl, Nat.sub_le j 1⟩ (Set.mem_insert _ _)
      rcases this with h2 | h2
      · simp only [Prod.mk.injEq] at h2
        omega
      · have := YoungDiagram.mem_iff_lt_rowLen.1 h2
        omega
    refine ⟨h1, or_iff_not_imp_left.2 fun hi => ?_⟩
    rcases hl (a := (i, j)) (b := (i - 1, j)) ⟨Nat.sub_le i 1, le_rfl⟩ (Set.mem_insert _ _)
      with h2 | h2
    · simp only [Prod.mk.injEq] at h2
      omega
    · exact h1 ▸ YoungDiagram.mem_iff_lt_rowLen.1 h2
  · rintro ⟨rfl, h⟩
    refine ⟨le_rfl, ?_⟩
    rintro a ⟨k, l⟩ ⟨hk, hl⟩ (rfl | ha)
    · dsimp only at hk hl
      rcases hk.eq_or_lt with rfl | hk
      · rcases hl.eq_or_lt with rfl | hl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (YoungDiagram.mem_iff_lt_rowLen.2 hl)
      · have h' := h.resolve_left (by omega)
        have := μ.rowLen_anti k (i - 1) (by omega)
        exact Set.mem_insert_of_mem _ (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))
    · exact Set.mem_insert_of_mem _ (μ.isLowerSet ⟨hk, hl⟩ ha)

/-- A box is removable from `μ` exactly if `μ` arises from a diagram by adding it. -/
theorem isRemovable_iff_exists {c : ℕ × ℕ} : IsRemovable μ c ↔
    ∃ ν : YoungDiagram, IsAddable ν c ∧ (μ : Set (ℕ × ℕ)) = insert c (ν : Set (ℕ × ℕ)) := by
  constructor
  · rintro ⟨hc, hl⟩
    have e : (μ : Set (ℕ × ℕ)) = insert c ((μ.cells.erase c : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rw [Finset.coe_erase, Set.insert_sdiff_singleton, Set.insert_eq_of_mem]
      · rfl
      · exact hc
    refine ⟨⟨μ.cells.erase c, hl⟩, ⟨fun h => ?_, ?_⟩, e⟩
    · exact Finset.notMem_erase c μ.cells h
    · have h := μ.isLowerSet
      rw [show (μ.cells : Set (ℕ × ℕ)) = (μ : Set (ℕ × ℕ)) from rfl, e] at h
      exact h
  · rintro ⟨ν, ⟨hc, -⟩, e⟩
    have hcμ : c ∈ μ := by
      have : c ∈ (μ : Set (ℕ × ℕ)) := e ▸ Set.mem_insert _ _
      exact this
    refine ⟨hcμ, ?_⟩
    have : ((μ.cells.erase c : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) = (ν : Set (ℕ × ℕ)) := by
      rw [Finset.coe_erase, show (μ.cells : Set (ℕ × ℕ)) = (μ : Set (ℕ × ℕ)) from rfl, e,
        Set.insert_sdiff_self_of_notMem]
      exact hc
    rw [this]
    exact ν.isLowerSet

/-- The removable boxes are the last boxes of the rows that are longer than the row below. -/
theorem isRemovable_iff : IsRemovable μ (i, j) ↔
    j + 1 = μ.rowLen i ∧ μ.rowLen (i + 1) < μ.rowLen i := by
  constructor
  · rintro ⟨hc, hl⟩
    have hc' := YoungDiagram.mem_iff_lt_rowLen.1 hc
    have key : ∀ k l, i ≤ k → j ≤ l → (k, l) ∈ μ → (k, l) = (i, j) := fun k l hk hl' hm => by
      by_contra hne
      have := hl (a := (k, l)) (b := (i, j)) ⟨hk, hl'⟩ (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hm⟩))
      exact Finset.notMem_erase _ _ (Finset.mem_coe.1 this)
    constructor
    · by_contra hne
      have := key i (j + 1) le_rfl (Nat.le_succ j) (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))
      simp at this
    · by_contra hne
      have := key (i + 1) j (Nat.le_succ i) le_rfl (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))
      simp at this
  · rintro ⟨h1, h2⟩
    refine ⟨YoungDiagram.mem_iff_lt_rowLen.2 (by omega), ?_⟩
    rintro ⟨a, b⟩ ⟨k, l⟩ ⟨hk, hl⟩ hm
    rw [Finset.mem_coe, Finset.mem_erase] at hm ⊢
    dsimp only at hk hl
    refine ⟨fun e => hm.1 ?_, μ.isLowerSet ⟨hk, hl⟩ hm.2⟩
    simp only [Prod.mk.injEq] at e ⊢
    have hb := YoungDiagram.mem_iff_lt_rowLen.1 hm.2
    rcases hk.eq_or_lt with h3 | h3
    · rw [← h3, e.1] at hb
      omega
    · have := μ.rowLen_anti (i + 1) a (by omega)
      omega

/-- Two addable boxes with the same content are equal. -/
theorem eq_of_content_eq {c d : ℕ × ℕ} (hc : IsAddable μ c) (hd : IsAddable μ d)
    (h : (c.2 : ℤ) - c.1 = d.2 - d.1) : c = d := by
  obtain ⟨i, j⟩ := c
  obtain ⟨k, l⟩ := d
  have hc' := (isAddable_iff.1 hc).1
  have hd' := (isAddable_iff.1 hd).1
  dsimp only at h
  rcases le_total i k with hik | hik
  · have := μ.rowLen_anti i k hik
    simp only [Prod.mk.injEq]
    omega
  · have := μ.rowLen_anti k i hik
    simp only [Prod.mk.injEq]
    omega

/-- Only the first box can be added to the empty diagram, and none can be removed. -/
theorem isAddable_bot (c : ℕ × ℕ) :
    (IsAddable ⊥ c ↔ c = (0, 0)) ∧ ¬ IsRemovable ⊥ c := by
  have h : ∀ i, (⊥ : YoungDiagram).rowLen i = 0 := fun i => by
    rw [YoungDiagram.rowLen_eq_card]
    rfl
  obtain ⟨i, j⟩ := c
  constructor
  · rw [isAddable_iff, h, h, Prod.mk.injEq]
    omega
  · rw [isRemovable_iff, h, h]
    omega

/-- The hook with three boxes has three addable and two removable boxes. -/
theorem isAddable_hook (c : ℕ × ℕ) :
    (IsAddable (YoungDiagram.ofRowLens [2, 1] (by decide)) c ↔
      c ∈ ({(0, 2), (1, 1), (2, 0)} : Finset (ℕ × ℕ))) ∧
    (IsRemovable (YoungDiagram.ofRowLens [2, 1] (by decide)) c ↔
      c ∈ ({(0, 1), (1, 0)} : Finset (ℕ × ℕ))) := by
  obtain ⟨i, j⟩ := c
  set μ := YoungDiagram.ofRowLens [2, 1] (by decide) with hμ
  have h : ∀ i j, (i, j) ∈ μ ↔ (i = 0 ∧ j < 2) ∨ (i = 1 ∧ j < 1) := fun i j => by
    rw [hμ, YoungDiagram.mem_ofRowLens]
    rcases i with _ | _ | i <;> simp
  have h0 : μ.rowLen 0 = 2 := by
    have h1 := (h 0 1).2 (by omega)
    have h2 := mt (h 0 2).1 (by omega)
    rw [YoungDiagram.mem_iff_lt_rowLen] at h1 h2
    omega
  have h1 : μ.rowLen 1 = 1 := by
    have h1 := (h 1 0).2 (by omega)
    have h2 := mt (h 1 1).1 (by omega)
    rw [YoungDiagram.mem_iff_lt_rowLen] at h1 h2
    omega
  have h2 : ∀ i, μ.rowLen (i + 2) = 0 := fun i => by
    have h2 := mt (h (i + 2) 0).1 (by omega)
    rw [YoungDiagram.mem_iff_lt_rowLen] at h2
    omega
  rw [isAddable_iff, isRemovable_iff]
  rcases i with _ | _ | _ | i
  · simp [h0, h1]
  · simp [h0, h1, h2 0]
  · simp [h2 0, h1, h2 1]
  · have h3 := h2 (i + 1)
    have h4 := h2 i
    rw [show i + 1 + 2 = i + 1 + 1 + 1 from rfl] at h3
    rw [show i + 2 = i + 1 + 1 from rfl] at h4
    simp [h3, h4]

end Published2.YoungDiagram.AddableSanity
