/-
Tests for vertical strips.
-/
import Canon.Lemmas.Hecke.Seminormal.SkewSymmetric
import Canon.Lemmas.Young.Covers
import Canon.Published2.Partition.VerticalStrip

/-!
# Tests for vertical strips

The strips that can be added to a partition correspond to sets of rows; the number of cells; the
strips with one cell are the covers in Young's lattice; transposing gives horizontal strips; the
vertical strips on the empty partition are the columns; the two ways to add two cells in different
rows to the partition `(1)`, and a skew diagram with two cells in one row.
-/

namespace Published2.Partition.VerticalStripSanity

open YoungDiagram

variable {μ ν : YoungDiagram} {S : Finset ℕ}

/-- Value. The rows of the diagram with a strip added. -/
theorem rowLen_addStrip (h : CanAddStrip μ S) (i : ℕ) :
    (addStrip μ S h).rowLen i = μ.rowLen i + if i ∈ S then 1 else 0 := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← mem_iff_lt_rowLen, ← mem_cells, addStrip]
  simp only [Finset.mem_union, mem_cells, mem_iff_lt_rowLen, Finset.mem_image, Prod.mk.injEq]
  by_cases hi : i ∈ S
  · rw [if_pos hi, Nat.lt_succ_iff_lt_or_eq]
    exact or_congr_right ⟨fun ⟨_, _, h1, h2⟩ => h1 ▸ h2.symm, fun h => ⟨i, hi, rfl, h.symm⟩⟩
  · rw [if_neg hi, add_zero]
    exact or_iff_left fun ⟨_, h0, h1, _⟩ => hi (h1 ▸ h0)

/-- Two diagrams with the same rows are equal. -/
theorem eq_of_rowLen (h : ∀ i, μ.rowLen i = ν.rowLen i) : μ = ν :=
  SetLike.ext fun ⟨i, j⟩ => by rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, h]

/-- Property. What is added is a vertical strip. -/
theorem isVerticalStrip_addStrip (h : CanAddStrip μ S) : IsVerticalStrip μ (addStrip μ S h) := by
  refine ⟨fun c hc => Finset.mem_union_left _ hc, fun i => ?_⟩
  rw [rowLen_addStrip]
  split_ifs <;> omega

/-- Property. Every vertical strip on `μ` is added to `μ` by exactly one set of rows, the rows that
it makes longer. -/
theorem existsUnique_addStrip (h : IsVerticalStrip μ ν) :
    ∃! S : Finset ℕ, ∃ hS : CanAddStrip μ S, addStrip μ S hS = ν := by
  have hle : ∀ i, μ.rowLen i ≤ ν.rowLen i := fun i => by
    by_contra hlt
    exact lt_irrefl _ (mem_iff_lt_rowLen.1 (h.1 (mem_iff_lt_rowLen.2 (not_le.1 hlt))))
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, ∀ i, i ∈ S ↔ μ.rowLen i < ν.rowLen i := by
    refine ⟨(Finset.range (ν.colLen 0)).filter fun i => μ.rowLen i < ν.rowLen i, fun i => ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact and_iff_right_of_imp fun hi =>
      mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 (Nat.zero_lt_of_lt hi))
  have hrow : ∀ i, ν.rowLen i = μ.rowLen i + if i ∈ S then 1 else 0 := fun i => by
    have h1 := hle i
    have h2 := h.2 i
    have h3 := hS i
    split_ifs with hi
    · have := h3.1 hi
      omega
    · have := mt h3.2 hi
      omega
  have hadd : CanAddStrip μ S := fun i j hij => by
    simp only [← hrow]
    exact ν.rowLen_anti i j hij
  refine ⟨S, ⟨hadd, eq_of_rowLen fun i => by rw [rowLen_addStrip, ← hrow]⟩, ?_⟩
  rintro T ⟨hT, rfl⟩
  ext i
  rw [hS, rowLen_addStrip]
  split_ifs with hi
  · exact iff_of_true hi (Nat.lt_succ_self _)
  · exact iff_of_false hi (lt_irrefl _)

/-- Value. The diagram grows by one cell for each row of the set. -/
theorem card_addStrip (h : CanAddStrip μ S) : (addStrip μ S h).card = μ.card + S.card := by
  have hd : Disjoint μ.cells (S.image fun i => (i, μ.rowLen i)) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ hm hi
    obtain ⟨k, _, hk⟩ := Finset.mem_image.1 hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hk
    exact lt_irrefl _ (mem_iff_lt_rowLen.1 hm)
  rw [YoungDiagram.card, addStrip, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ fun i j hij => congrArg Prod.fst hij]

/-- Link. The vertical strips of one cell are the coverings in Young's lattice. -/
theorem covBy_iff_isVerticalStrip :
    μ ⋖ ν ↔ IsVerticalStrip μ ν ∧ ν.card = μ.card + 1 := by
  refine covBy_iff.trans ⟨fun h => ⟨⟨h.1, fun i => ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  by_contra hi
  have hsub : {(i, μ.rowLen i), (i, μ.rowLen i + 1)} ⊆ ν.cells \ μ.cells := by
    intro c hc
    rw [Finset.mem_insert, Finset.mem_singleton] at hc
    rw [Finset.mem_sdiff, mem_cells, mem_cells]
    rcases hc with rfl | rfl <;> rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen] <;> omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_pair (by simp), Finset.card_sdiff_of_subset (cells_subset_iff.2 h.1)] at h1
  have := h.2
  simp only [YoungDiagram.card] at this
  omega

/-- Link. Transposing turns vertical strips into horizontal strips, which have at most one cell in
each column. -/
theorem isVerticalStrip_iff_transpose :
    IsVerticalStrip μ ν ↔ IsHorizontalStrip μ.transpose ν.transpose := by
  refine and_congr transpose_le_iff.symm ⟨fun h i => ?_, fun h i => ?_⟩
  · rw [rowLen_transpose, rowLen_transpose]
    by_contra hi
    have h1 := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 (not_le.1 hi))
    have h2 := h (μ.colLen i)
    have h3 : ¬ i < μ.rowLen (μ.colLen i) := fun hm =>
      lt_irrefl _ (mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 hm))
    omega
  · by_contra hi
    have h1 := h (μ.rowLen i)
    rw [rowLen_transpose, rowLen_transpose] at h1
    have h2 := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 (not_le.1 hi))
    have h3 : ¬ i < μ.colLen (μ.rowLen i) := fun hm =>
      lt_irrefl _ (mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 hm))
    omega

/-- The empty diagram has empty rows. -/
theorem rowLen_bot (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 :=
  Nat.eq_zero_of_not_pos fun h => notMem_bot (i, 0) (mem_iff_lt_rowLen.2 h)

/-- Example. The sets of rows to which a cell can be added in the empty diagram are the sets
`{0, …, n - 1}`: the vertical strips on the empty diagram are the columns. -/
theorem canAddStrip_bot_iff : CanAddStrip ⊥ S ↔ S = Finset.range S.card := by
  constructor
  · intro h
    have hdown : ∀ i ∈ S, ∀ j ≤ i, j ∈ S := fun i hi j hj => by
      have := h hj
      simp only [rowLen_bot, if_pos hi] at this
      by_contra hj'
      simp [hj'] at this
    have hsub : S ⊆ Finset.range S.card := fun i hi => by
      have h1 : Finset.range (i + 1) ⊆ S := fun j hj =>
        hdown i hi j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      have h2 := Finset.card_le_card h1
      rw [Finset.card_range] at h2
      exact Finset.mem_range.2 h2
    exact Finset.eq_of_subset_of_card_le hsub (Finset.card_range _).le
  · intro h i j hij
    rw [h]
    simp only [rowLen_bot, Finset.mem_range]
    split_ifs <;> omega

/-- Example. A column of two cells is a vertical strip on the empty diagram. -/
theorem isVerticalStrip_column : IsVerticalStrip ⊥ (ofRowLens [1, 1] (by decide)) := by
  refine ⟨bot_le, fun i => ?_⟩
  by_contra hi
  obtain ⟨h1, h2⟩ := mem_ofRowLens.1 (mem_iff_lt_rowLen.2 (not_le.1 hi))
  simp only [List.length_cons, List.length_nil] at h1
  interval_cases i <;> simp at h2

/-- Non-example. A row of two cells is not a vertical strip on the empty diagram. -/
theorem not_isVerticalStrip_row : ¬ IsVerticalStrip ⊥ (ofRowLens [2] (by decide)) := by
  intro h
  have h1 := h.2 0
  rw [rowLen_bot, show (ofRowLens [2] (by decide)).rowLen 0 = 2 from
    rowLen_ofRowLens (w := [2]) (hw := by decide) ⟨0, by simp⟩] at h1
  omega

/-- Example. A cell can be added to each of the first two rows of the empty diagram, although it
cannot be added to the second row alone. -/
theorem canAddStrip_bot_pair : CanAddStrip ⊥ {0, 1} :=
  canAddStrip_bot_iff.2 (by decide)

/-- Non-example. No cell can be added to the second row alone. -/
theorem not_canAddStrip_bot_one : ¬ CanAddStrip ⊥ {1} := fun h =>
  absurd (canAddStrip_bot_iff.1 h) (by decide)

/-- Value. The empty diagram with a cell added to the first row is the diagram of one cell. -/
theorem addStrip_bot_zero (h : CanAddStrip ⊥ {0}) :
    addStrip ⊥ {0} h = ofRowLens [1] (by decide) := by
  refine eq_of_rowLen fun i => ?_
  rw [rowLen_addStrip, rowLen_bot]
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← mem_iff_lt_rowLen, mem_ofRowLens]
  simp only [Finset.mem_singleton, List.length_singleton]
  split_ifs with hi
  · subst hi
    exact ⟨fun h => ⟨Nat.one_pos, by simpa using h⟩, fun ⟨_, h⟩ => by simpa using h⟩
  · exact iff_of_false (Nat.not_lt_zero j) fun ⟨h, _⟩ => hi (Nat.lt_one_iff.1 h)

/-- Example. Two cells in different rows are added to the partition `(1)` in two ways, which give
`(2, 1)` and `(1, 1, 1)`. -/
theorem canAddStrip_one_iff (h : S.card = 2) :
    CanAddStrip (ofRowLens [1] (by decide)) S ↔ S = {0, 1} ∨ S = {1, 2} := by
  have hrow : ∀ i, (ofRowLens [1] (by decide)).rowLen i = if i = 0 then 1 else 0 := fun i => by
    have h0 : CanAddStrip ⊥ {0} := canAddStrip_bot_iff.2 (by decide)
    rw [← addStrip_bot_zero h0, rowLen_addStrip, rowLen_bot]
    simp
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
  constructor
  · intro hS
    have key : ∀ i ∈ ({a, b} : Finset ℕ), 2 ≤ i → i - 1 ∈ ({a, b} : Finset ℕ) := by
      intro i hi h2
      have := hS (Nat.sub_le i 1)
      simp only [hrow, if_pos hi] at this
      by_contra hi'
      rw [if_neg hi', if_neg (by omega), if_neg (by omega)] at this
      omega
    have ha := key a (by simp)
    have hb := key b (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    have hcase : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro hS i j hij
    rcases hS with hS | hS <;> rw [hS] <;>
      simp only [hrow, Finset.mem_insert, Finset.mem_singleton] <;> split_ifs <;> omega

end Published2.Partition.VerticalStripSanity
