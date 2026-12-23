import Canon.Published.Young.BetaSet
import Canon.Published.Young.MovableBead

/-!
# Tests for the movable beads of an abacus

* Let the beads lie at the beta-numbers of a partition. The bead of a row can move exactly when the
  row can take one more box.
* Let the first row of a partition be at most `K` longer than the `k`-th, and put the beads of the
  first `k` rows on a circle with `k + K` positions. The bead of a row can move exactly when the row
  can take one more box and the new partition satisfies the same condition.
* On a circle with `l` positions some bead can move exactly when there are beads and empty
  positions.
* On a circle with four positions and beads at `3` and `0` only the bead at `0` can move.
-/

namespace Published.Young.MovableBeadSanity

/-- A box can be added at the end of a row exactly when all the rows above are longer. -/
theorem exists_cells_eq_insert_iff (μ : YoungDiagram) (i : ℕ) :
    (∃ ν : YoungDiagram, ν.cells = insert (i, μ.rowLen i) μ.cells) ↔
      ∀ j < i, μ.rowLen i < μ.rowLen j := by
  constructor
  · rintro ⟨ν, hν⟩ j hj
    have h1 : (i, μ.rowLen i) ∈ ν := by
      rw [← YoungDiagram.mem_cells, hν]
      exact Finset.mem_insert_self _ _
    have h2 := ν.up_left_mem hj.le le_rfl h1
    rw [← YoungDiagram.mem_cells, hν, Finset.mem_insert] at h2
    rcases h2 with h2 | h2
    · exact absurd (Prod.mk.inj h2).1 hj.ne
    · exact YoungDiagram.mem_iff_lt_rowLen.1 h2
  · intro h
    refine ⟨⟨insert (i, μ.rowLen i) μ.cells, ?_⟩, rfl⟩
    rintro ⟨a, b⟩ ⟨c, d⟩ hle hab
    obtain ⟨hca, hdb⟩ : c ≤ a ∧ d ≤ b := hle
    rw [Finset.mem_coe, Finset.mem_insert] at hab ⊢
    rcases hab with hab | hab
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      rcases hca.lt_or_eq with h1 | rfl
      · exact Or.inr (YoungDiagram.mem_iff_lt_rowLen.2 (hdb.trans_lt (h c h1)))
      · rcases hdb.lt_or_eq with h1 | rfl
        · exact Or.inr (YoungDiagram.mem_iff_lt_rowLen.2 h1)
        · exact Or.inl rfl
    · exact Or.inr (μ.up_left_mem hca hdb hab)

/-- The row lengths after a box has been added at the end of the row `i`. -/
theorem rowLen_of_cells_eq_insert {μ ν : YoungDiagram} {i : ℕ}
    (h : ν.cells = insert (i, μ.rowLen i) μ.cells) (j : ℕ) :
    ν.rowLen j = if j = i then μ.rowLen i + 1 else μ.rowLen j := by
  refine eq_of_forall_lt_iff fun c => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_cells, h, Finset.mem_insert,
    Prod.mk.injEq, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  split_ifs with hj
  · subst hj
    omega
  · simp [hj]

/-- The bead of the row `i` of a partition can move exactly when a box can be added at the end of
this row. -/
theorem isMovableBead_betaSet_iff (μ : YoungDiagram) {i k : ℕ} (hi : i < k) :
    IsMovableBead (betaSet k μ : Set ℕ) (μ.rowLen i + (k - 1 - i)) ↔
      ∃ ν : YoungDiagram, ν.cells = insert (i, μ.rowLen i) μ.cells := by
  rw [exists_cells_eq_insert_iff]
  simp only [IsMovableBead, betaSet, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
    not_exists, not_and]
  constructor
  · rintro ⟨-, h⟩ j hj
    have h1 := μ.rowLen_anti j (i - 1) (by omega)
    have h2 := μ.rowLen_anti (i - 1) i (by omega)
    have h3 := h (i - 1) (by omega)
    omega
  · refine fun h => ⟨⟨i, hi, rfl⟩, fun j hj => ?_⟩
    rcases lt_trichotomy j i with h2 | rfl | h2
    · have := h j h2
      omega
    · omega
    · have := μ.rowLen_anti i j h2.le
      omega

/-- Let the first row of a partition be at most `K` longer than the `k`-th, and put the beads of its
first `k` rows on a circle with `k + K` positions. The bead of a row can move exactly when a box can
be added at the end of this row such that the first row is still at most `K` longer than the
`k`-th. -/
theorem isMovableBead_beadRunners_iff (μ : YoungDiagram) {i k K : ℕ} (hi : i < k) (hK : 0 < K)
    (hμ : μ.rowLen 0 ≤ μ.rowLen (k - 1) + K) :
    IsMovableBead (beadRunners (k + K) k μ : Set (ZMod (k + K)))
        ((μ.rowLen i + (k - 1 - i) : ℕ) : ZMod (k + K)) ↔
      ∃ ν : YoungDiagram, ν.cells = insert (i, μ.rowLen i) μ.cells ∧
        ν.rowLen 0 ≤ ν.rowLen (k - 1) + K := by
  have hanti := μ.rowLen_anti
  have key : (∃ ν : YoungDiagram, ν.cells = insert (i, μ.rowLen i) μ.cells ∧
      ν.rowLen 0 ≤ ν.rowLen (k - 1) + K) ↔ (∀ j < i, μ.rowLen i < μ.rowLen j) ∧
        (i = 0 → k ≠ 1 → μ.rowLen 0 < μ.rowLen (k - 1) + K) := by
    rw [← exists_cells_eq_insert_iff, ← exists_and_right]
    refine exists_congr fun ν => and_congr_right fun hν => ?_
    rw [rowLen_of_cells_eq_insert hν, rowLen_of_cells_eq_insert hν]
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [if_pos rfl]
      split_ifs with h1
      · rw [h1] at hμ ⊢
        omega
      · omega
    · rw [if_neg h0.ne]
      split_ifs with h1
      · rw [h1] at hμ
        omega
      · omega
  have hmem (b : ℕ) : (b : ZMod (k + K)) ∈ (beadRunners (k + K) k μ : Set (ZMod (k + K))) ↔
      ∃ j < k, ((k + K : ℕ) : ℤ) ∣ b - (μ.rowLen j + (k - 1 - j) : ℕ) := by
    simp only [beadRunners, betaSet, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      exists_exists_and_eq_and]
    refine exists_congr fun j => and_congr_right fun _ => ?_
    rw [← Int.cast_natCast, ← Int.cast_natCast b, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hi0 := hanti 0 i (Nat.zero_le i)
  have hik := hanti i (k - 1) (by omega)
  rw [key, IsMovableBead, ← Nat.cast_succ, hmem, hmem]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun j hj => ?_, ?_⟩
    · have h1 := hanti j (i - 1) (by omega)
      have h2 := hanti (i - 1) i (by omega)
      by_contra h3
      refine h ⟨i - 1, by omega, ?_⟩
      rw [sub_eq_zero.2]
      · exact dvd_zero _
      · congr 1
        omega
    · rintro rfl hk
      by_contra h3
      refine h ⟨k - 1, by omega, ?_⟩
      exact ⟨1, by push_cast; omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨i, hi, by rw [sub_self]; exact dvd_zero _⟩, ?_⟩
    rintro ⟨j, hj, t, ht⟩
    have hj0 := hanti 0 j (Nat.zero_le j)
    have hjk := hanti j (k - 1) (by omega)
    have ht1 : t < 2 := by
      by_contra h
      have : ((k + K : ℕ) : ℤ) * 2 ≤ (k + K : ℕ) * t :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
      omega
    have ht0 : -1 < t := by
      by_contra h
      have : ((k + K : ℕ) : ℤ) * t ≤ (k + K : ℕ) * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
      omega
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · rcases lt_or_ge j i with h3 | h3
      · have := h1 j h3
        omega
      · have := hanti i j h3
        omega
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · rcases eq_or_ne k 1 with rfl | h4
        · obtain rfl : j = 0 := by omega
          omega
        · have := h2 rfl h4
          omega
      · omega

/-- On a circle with `l` positions some bead can move exactly when there is a bead and an empty
position. -/
theorem exists_isMovableBead_iff {l : ℕ} [NeZero l] (B : Set (ZMod l)) :
    (∃ a, IsMovableBead B a) ↔ B.Nonempty ∧ B ≠ Set.univ := by
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨a, ha⟩, fun hB => h (hB ▸ Set.mem_univ _)⟩
  · rintro ⟨⟨a, ha⟩, hB⟩
    by_contra h
    refine hB (Set.eq_univ_of_forall fun b => ?_)
    have hn : ∀ n : ℕ, a + n ∈ B := by
      intro n
      induction n with
      | zero => simpa using ha
      | succ n ih =>
        by_contra h1
        refine h ⟨a + n, ih, ?_⟩
        rwa [add_assoc, ← Nat.cast_succ]
    have := hn (b - a).val
    rwa [ZMod.natCast_val, ZMod.cast_id', id, add_sub_cancel] at this

/-- On a circle with four positions and beads at `3` and `0`, the bead at `0` can move. The bead at
`3` is followed by the one at `0`, and there is no bead at `1`. -/
theorem isMovableBead_zmod_four :
    IsMovableBead ({3, 0} : Set (ZMod 4)) 0 ∧ ¬ IsMovableBead ({3, 0} : Set (ZMod 4)) 3 ∧
      ¬ IsMovableBead ({3, 0} : Set (ZMod 4)) 1 := by
  simp only [IsMovableBead, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

end Published.Young.MovableBeadSanity
