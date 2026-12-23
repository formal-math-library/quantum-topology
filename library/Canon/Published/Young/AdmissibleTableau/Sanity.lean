import Canon.Lemmas.Links.Young.AdmissibleTableau
import Canon.Published.Young.AdmissibleTableau
import Mathlib.Data.Fintype.Perm

/-!
# Tests for admissible standard tableaux

* The shapes that remain of a standard tableau grow from the empty diagram to its own shape, by one
  cell in each step, and the admissible tableaux are the ways to do this within the
  `(k, r)`-diagrams.
* The numbers of admissible tableaux of small shapes. The square with four cells is a
  `(2, 3)`-diagram, but only one of its two standard tableaux is `(2, 3)`-admissible.
* If `r` is at least `n + k`, all standard tableaux with `n` cells and at most `k` rows are
  admissible.
-/

namespace Published.Young.AdmissibleTableauSanity

variable {μ : YoungDiagram} {n : ℕ} {k r : ℕ}

/-- The shapes that remain of a standard tableau grow from the empty diagram to its own shape. -/
theorem truncatedShape_chain (t : StandardTableau μ.cells n) :
    truncatedShape t 0 = ⊥ ∧ truncatedShape t n = μ ∧ Monotone (truncatedShape t) ∧
      ∀ j ≤ n, (truncatedShape t j).card = j := by
  refine ⟨?_, truncatedShape_self t, truncatedShape_mono t, fun j => card_truncatedShape t⟩
  exact YoungDiagram.ext (Finset.card_eq_zero.1 (card_truncatedShape t n.zero_le))

/-- The shape of an admissible tableau is a `(k, r)`-diagram with `n` cells. -/
theorem shape_of_admissibleTableau (t : AdmissibleTableau k r μ n) :
    μ.IsWenzlDiagram k r ∧ μ.card = n := by
  have h := t.2 n le_rfl
  have h' := card_truncatedShape t.1 le_rfl
  rw [truncatedShape_self] at h h'
  exact ⟨h, h'⟩

/-- The admissible standard tableaux of shape `μ` are the paths from the empty diagram to `μ` that
add one cell in each step and stay within the `(k, r)`-diagrams. -/
theorem exists_equiv_path (k r : ℕ) (μ : YoungDiagram) (n : ℕ) :
    ∃ e : AdmissibleTableau k r μ n ≃ {p : Fin (n + 1) → YoungDiagram //
        Monotone p ∧ (∀ j, (p j).card = j) ∧ p (Fin.last n) = μ ∧ ∀ j, (p j).IsWenzlDiagram k r},
      ∀ t j, (e t).1 j = truncatedShape t.1 j := by
  refine ⟨Equiv.ofBijective (fun t => ⟨fun j => truncatedShape t.1 j,
    fun i j hij => truncatedShape_mono t.1 hij,
    fun j => card_truncatedShape t.1 (Nat.lt_succ_iff.1 j.2), truncatedShape_self t.1,
    fun j => t.2 j (Nat.lt_succ_iff.1 j.2)⟩) ⟨fun t u h => ?_, fun p => ?_⟩, fun t j => rfl⟩
  · refine Subtype.ext (eq_of_truncatedShape_eq fun j hj => ?_)
    exact congrFun (congrArg Subtype.val h) ⟨j, Nat.lt_succ_of_le hj⟩
  · obtain ⟨p, hp, hc, hμ, ha⟩ := p
    obtain ⟨t, ht⟩ := exists_standardTableau p hp hc hμ
    exact ⟨⟨t, fun j hj => ht ⟨j, Nat.lt_succ_of_le hj⟩ ▸ ha _⟩, Subtype.ext (funext ht)⟩

/-- Admissibility in terms of the numbers of cells in the first column and in two rows. -/
theorem isAdmissible_iff (t : StandardTableau μ.cells n) :
    IsAdmissible k r t ↔ ∀ j : Fin (n + 1), ((truncatedShape t j).col 0).card ≤ k ∧
      ((truncatedShape t j).row 0).card + k ≤ ((truncatedShape t j).row (k - 1)).card + r := by
  simp only [← YoungDiagram.colLen_eq_card, ← YoungDiagram.rowLen_eq_card]
  exact ⟨fun h j => h j (Nat.lt_succ_iff.1 j.2), fun h j hj => h ⟨j, Nat.lt_succ_of_le hj⟩⟩

/-- Both standard tableaux of the square with four cells are `(2, 4)`-admissible. -/
theorem card_square_four :
    Fintype.card (AdmissibleTableau 2 4 (.ofRowLens [2, 2] (by decide)) 4) = 2 := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun t => isAdmissible_iff t)]
  decide +kernel

/-- The square with four cells is a `(2, 3)`-diagram, but only one of its two standard tableaux is
`(2, 3)`-admissible. -/
theorem card_square_three :
    Fintype.card (AdmissibleTableau 2 3 (.ofRowLens [2, 2] (by decide)) 4) = 1 := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun t => isAdmissible_iff t)]
  decide +kernel

/-- The `(2, 3)`-admissible standard tableau of the square begins with the first column. -/
theorem square_three (t : AdmissibleTableau 2 3 (.ofRowLens [2, 2] (by decide)) 4) :
    t.1.1 ⟨(1, 0), by decide⟩ = 1 := by
  revert t
  rw [Subtype.forall]
  simp only [isAdmissible_iff]
  decide +kernel

/-- A row of two cells is no `(2, 3)`-diagram and a column of two cells is no `(1, 4)`-diagram, so
they have no admissible tableaux; for `(2, 4)` both have one. -/
theorem card_domino :
    Fintype.card (AdmissibleTableau 2 3 (.ofRowLens [2] (by decide)) 2) = 0 ∧
      Fintype.card (AdmissibleTableau 1 4 (.ofRowLens [1, 1] (by decide)) 2) = 0 ∧
      Fintype.card (AdmissibleTableau 2 4 (.ofRowLens [2] (by decide)) 2) = 1 ∧
      Fintype.card (AdmissibleTableau 2 4 (.ofRowLens [1, 1] (by decide)) 2) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [Fintype.card_congr (Equiv.subtypeEquivRight fun t => isAdmissible_iff t)]
    decide +kernel

/-- If `r` is at least `n + k`, all standard tableaux with at most `k` rows are admissible. -/
theorem isAdmissible_of_le (h : n + k ≤ r) (hμ : μ.colLen 0 ≤ k) (t : StandardTableau μ.cells n) :
    IsAdmissible k r t := by
  intro j hj
  refine ⟨not_lt.1 fun hk => ?_, ?_⟩
  · rw [← YoungDiagram.mem_iff_lt_colLen] at hk
    have := truncatedShape_mono t hj hk
    rw [truncatedShape_self] at this
    exact hμ.not_gt (YoungDiagram.mem_iff_lt_colLen.1 this)
  · have h1 : (truncatedShape t j).rowLen 0 ≤ (truncatedShape t j).card := by
      rw [YoungDiagram.rowLen_eq_card]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    rw [card_truncatedShape t hj] at h1
    omega

end Published.Young.AdmissibleTableauSanity
