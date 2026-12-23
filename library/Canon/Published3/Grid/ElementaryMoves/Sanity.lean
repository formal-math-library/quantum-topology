/-
Tests for the one-step moves on grid diagrams.
-/
import Canon.Published3.Grid.ElementaryMoves
import Canon.Published3.Grid.Symmetry
import Canon.Grid.Moves.Sanity

/-!
# Tests for `IsElementaryShift` and `IsColumnCommutation`

Small diagrams, the relation between the elementary shifts and the cyclic permutations that they
generate, and the relation between the column commutations on the torus and the commutations of
planar diagrams.
-/

namespace Published3.Grid

open Equiv

variable {n : ℕ}

/-! ### Elementary shifts -/

/-- Moving the first column of a diagram of the figure-eight knot to the far right.  Its `O`s lie
in the rows `0, 1, 3, 2, 5, 4` and its `X`s in the rows `2, 5, 0, 4, 3, 1` of the columns
`0, …, 5`. -/
theorem exists_isElementaryShift_figureEight :
    ∃ G', IsElementaryShift
        ⟨swap 2 3 * swap 4 5, swap 0 2 * swap 1 5 * swap 3 4, by decide⟩ G' ∧
      (fun i => G'.O i) = ![1, 3, 2, 5, 4, 0] ∧ (fun i => G'.X i) = ![5, 0, 4, 3, 1, 2] :=
  ⟨⟨swap 2 3 * swap 4 5 * finRotate 6, swap 0 2 * swap 1 5 * swap 3 4 * finRotate 6, by decide⟩,
    ⟨finRotate 6, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩, by decide, by decide⟩

/-- Moving the highest row of the same diagram to the bottom: every other row moves up by one. -/
theorem exists_isElementaryShift_figureEight_row :
    ∃ G', IsElementaryShift
        ⟨swap 2 3 * swap 4 5, swap 0 2 * swap 1 5 * swap 3 4, by decide⟩ G' ∧
      (fun i => G'.O i) = ![1, 2, 4, 3, 0, 5] ∧ (fun i => G'.X i) = ![3, 0, 1, 5, 4, 2] :=
  ⟨⟨finRotate 6 * (swap 2 3 * swap 4 5), finRotate 6 * (swap 0 2 * swap 1 5 * swap 3 4), by decide⟩,
    ⟨finRotate 6, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩, by decide, by decide⟩

set_option maxRecDepth 100000 in
/-- The diagram of the unlink with the `O`s in the rows `0, 1, 2, 3` and the `X`s in the rows
`1, 0, 3, 2` has four elementary shifts, all different: two of its columns and two of its rows can
be moved. -/
theorem card_isElementaryShift_unlink :
    Fintype.card {G' : Grid.Diagram 4 //
      IsElementaryShift ⟨1, swap 0 1 * swap 2 3, by decide⟩ G'} = 4 := by
  decide

/-- Moving the first column of that diagram to the far right. -/
theorem isElementaryShift_unlink_first :
    IsElementaryShift ⟨1, swap 0 1 * swap 2 3, by decide⟩
      (⟨finRotate 4, swap 0 1 * swap 2 3 * finRotate 4, by decide⟩ : Grid.Diagram 4) := by
  decide

/-- Moving the last column of that diagram to the far left. -/
theorem isElementaryShift_unlink_last :
    IsElementaryShift ⟨1, swap 0 1 * swap 2 3, by decide⟩
      (⟨finRotate 4 ^ 3, swap 0 1 * swap 2 3 * finRotate 4 ^ 3, by decide⟩ : Grid.Diagram 4) := by
  decide

/-- Moving the first two columns of that diagram to the far right takes two elementary shifts. -/
theorem not_isElementaryShift_unlink_two :
    ¬ IsElementaryShift ⟨1, swap 0 1 * swap 2 3, by decide⟩
      (⟨finRotate 4 ^ 2, swap 0 1 * swap 2 3 * finRotate 4 ^ 2, by decide⟩ : Grid.Diagram 4) := by
  decide

/-- Exchanging the two inner columns is no elementary shift. -/
theorem not_isElementaryShift_swap :
    ¬ IsElementaryShift ⟨1, swap 0 1 * swap 2 3, by decide⟩
      (⟨swap 1 2, swap 0 1 * swap 2 3 * swap 1 2, by decide⟩ : Grid.Diagram 4) := by
  decide

/-- An elementary shift is undone by an elementary shift. -/
theorem IsElementaryShift.symm {G G' : Grid.Diagram n} (h : IsElementaryShift G G') :
    IsElementaryShift G' G := by
  obtain ⟨τ, hτ, h⟩ := h
  refine ⟨τ⁻¹, hτ.symm.imp (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl), ?_⟩
  rcases h with ⟨hO, hX⟩ | ⟨hO, hX⟩
  · exact Or.inl ⟨by rw [hO]; group, by rw [hX]; group⟩
  · exact Or.inr ⟨by rw [hO]; group, by rw [hX]; group⟩

/-- An elementary shift is a cyclic permutation of the rows and columns. -/
theorem IsElementaryShift.isCyclicPermutation {G G' : Grid.Diagram (n + 1)}
    (h : IsElementaryShift G G') : G.IsCyclicPermutation G' := by
  have key : ∀ {H H' : Grid.Diagram (n + 1)},
      (H'.O = H.O * finRotate (n + 1) ∧ H'.X = H.X * finRotate (n + 1) ∨
        H'.O = finRotate (n + 1) * H.O ∧ H'.X = finRotate (n + 1) * H.X) →
      H.IsCyclicPermutation H' := fun h =>
    h.elim (fun h => Grid.Diagram.isCyclicPermutation_of_columns h.1 h.2)
      fun h => Grid.Diagram.isCyclicPermutation_of_rows h.1 h.2
  obtain ⟨τ, rfl | rfl, h⟩ := h
  · exact key h
  · refine (Grid.Diagram.isCyclicPermutation_comm G' G).1 (key ?_)
    rcases h with ⟨hO, hX⟩ | ⟨hO, hX⟩
    · exact Or.inl ⟨by rw [hO]; ext; simp, by rw [hX]; ext; simp⟩
    · exact Or.inr ⟨by rw [hO]; ext; simp, by rw [hX]; ext; simp⟩

/-- Moving the highest row of a grid diagram to the bottom gives a grid diagram. -/
theorem exists_isElementaryShift_row (G : Grid.Diagram n) :
    ∃ G', G'.O = finRotate n * G.O ∧ G'.X = finRotate n * G.X ∧ IsElementaryShift G G' :=
  ⟨⟨finRotate n * G.O, finRotate n * G.X, fun i h => G.O_ne_X i ((finRotate n).injective h)⟩,
    rfl, rfl, _, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- Moving the first column of a grid diagram to the far right gives a grid diagram. -/
theorem exists_isElementaryShift_column (G : Grid.Diagram n) :
    ∃ G', G'.O = G.O * finRotate n ∧ G'.X = G.X * finRotate n ∧ IsElementaryShift G G' :=
  ⟨⟨G.O * finRotate n, G.X * finRotate n, fun _ => G.O_ne_X _⟩,
    rfl, rfl, _, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- The cyclic permutations of a grid diagram are the results of finitely many elementary
shifts. -/
theorem reflTransGen_isElementaryShift_iff (G G' : Grid.Diagram (n + 1)) :
    Relation.ReflTransGen IsElementaryShift G G' ↔ G.IsCyclicPermutation G' := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | refl => exact G.isCyclicPermutation_refl
    | tail _ h ih => exact ih.trans h.isCyclicPermutation
  · obtain ⟨a, b, hO, hX⟩ := (Grid.Diagram.isCyclicPermutation_iff_pow G G').1 h
    have rows : ∀ a : ℕ, ∃ H : Grid.Diagram (n + 1), H.O = finRotate (n + 1) ^ a * G.O ∧
        H.X = finRotate (n + 1) ^ a * G.X ∧ Relation.ReflTransGen IsElementaryShift G H := by
      intro a
      induction a with
      | zero => exact ⟨G, by simp, by simp, .refl⟩
      | succ a ih =>
        obtain ⟨H, hO, hX, hH⟩ := ih
        obtain ⟨K, hKO, hKX, hK⟩ := exists_isElementaryShift_row H
        exact ⟨K, by rw [hKO, hO, pow_succ', mul_assoc], by rw [hKX, hX, pow_succ', mul_assoc],
          hH.tail hK⟩
    obtain ⟨H, hHO, hHX, hH⟩ := rows a
    have columns : ∀ b : ℕ, ∃ K : Grid.Diagram (n + 1), K.O = H.O * finRotate (n + 1) ^ b ∧
        K.X = H.X * finRotate (n + 1) ^ b ∧ Relation.ReflTransGen IsElementaryShift G K := by
      intro b
      induction b with
      | zero => exact ⟨H, by simp, by simp, hH⟩
      | succ b ih =>
        obtain ⟨K, hO, hX, hK⟩ := ih
        obtain ⟨L, hLO, hLX, hL⟩ := exists_isElementaryShift_column K
        exact ⟨L, by rw [hLO, hO, pow_succ, mul_assoc], by rw [hLX, hX, pow_succ, mul_assoc],
          hK.tail hL⟩
    obtain ⟨K, hKO, hKX, hK⟩ := columns b
    have hO' : K.O = G'.O := by rw [hKO, hO, hHO]
    have hX' : K.X = G'.X := by rw [hKX, hX, hHX]
    have : K = G' := by
      cases K; cases G'; simp_all
    exact this ▸ hK

/-! ### Exchanging two columns -/

/-- Exchanging the columns `0` and `2` of the diagram of the trefoil with the `O` of each column `i`
in the row `i + 1` and its `X` in the row `i + 3`. -/
theorem swapColumns_trefoil :
    (fun i => (swapColumns ⟨finRotate 5, finRotate 5 ^ 3, by decide⟩ 0 2).O i) = ![3, 2, 1, 4, 0] ∧
      (fun i => (swapColumns ⟨finRotate 5, finRotate 5 ^ 3, by decide⟩ 0 2).X i) =
        ![0, 4, 3, 1, 2] := by
  decide

/-- Exchanging two columns twice gives back the diagram. -/
theorem swapColumns_swapColumns (G : Grid.Diagram n) (i j : Fin n) :
    swapColumns (swapColumns G i j) i j = G := by
  cases G
  simp [swapColumns, mul_assoc]

/-- Exchanging two columns does not change the number of components of the link. -/
theorem card_component_swapColumns (G : Grid.Diagram n) (i j : Fin n) :
    Fintype.card (swapColumns G i j).Component = Fintype.card G.Component := by
  refine Grid.Diagram.card_component_eq_of_next_conj (swap i j) ?_
  simp only [Grid.Diagram.next, swapColumns, mul_inv_rev, swap_inv, mul_assoc]

/-! ### Column commutations -/

/-- A column commutation exchanges two neighbouring columns whose decorations do not interleave. -/
theorem isColumnCommutation_iff (G G' : Grid.Diagram n) :
    IsColumnCommutation G G' ↔ ∃ i j, finRotate n i = j ∧
      Grid.Diagram.OnOneArc (G.O i) (G.X i) (G.O j) (G.X j) ∧ G' = swapColumns G i j := by
  refine exists_congr fun i => exists_congr fun j => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  constructor
  · cases G'
    rintro ⟨rfl, rfl⟩
    rfl
  · exact fun h => ⟨congrArg Grid.Diagram.O h, congrArg Grid.Diagram.X h⟩

/-- In the unlink diagram made of two blocks of size `2` the columns `1` and `2` may be exchanged:
the decorations of column `1` lie in the rows `0` and `1`, those of column `2` in the rows `2` and
`3`. -/
theorem isColumnCommutation_unlink :
    IsColumnCommutation ⟨1, swap 0 1 * swap 2 3, by decide⟩
      (⟨swap 1 2, swap 0 1 * swap 2 3 * swap 1 2, by decide⟩ : Grid.Diagram 4) := by
  decide

/-- The last and the first column of that diagram are neighbours on the torus and may be exchanged
too. -/
theorem isColumnCommutation_unlink_across :
    IsColumnCommutation ⟨1, swap 0 1 * swap 2 3, by decide⟩
      (⟨swap 3 0, swap 0 1 * swap 2 3 * swap 3 0, by decide⟩ : Grid.Diagram 4) := by
  decide

/-- The columns `0` and `2` of that diagram may not be exchanged, since they are not neighbours. -/
theorem not_isColumnCommutation_unlink_far :
    ¬ IsColumnCommutation ⟨1, swap 0 1 * swap 2 3, by decide⟩
      (⟨swap 0 2, swap 0 1 * swap 2 3 * swap 0 2, by decide⟩ : Grid.Diagram 4) := by
  decide

/-- The first two columns of the diagram of the Hopf link with the `O`s on the diagonal and each `X`
two rows higher may not be exchanged, since their decorations interleave: the exchange would unlink
the two components. -/
theorem not_isColumnCommutation_hopf :
    ¬ IsColumnCommutation ⟨1, finRotate 4 ^ 2, by decide⟩
      (⟨swap 0 1, finRotate 4 ^ 2 * swap 0 1, by decide⟩ : Grid.Diagram 4) := by
  decide

/-- The diagram of the trefoil with the `O`s on the diagonal and each `X` two rows higher admits no
column commutation: the decorations of any two neighbouring columns interleave. -/
theorem not_isColumnCommutation_trefoil (G' : Grid.Diagram 5) :
    ¬ IsColumnCommutation ⟨1, finRotate 5 ^ 2, by decide⟩ G' := by
  rintro ⟨i, j, hij, h, -⟩
  revert i j
  decide

/-- A column commutation is undone by a column commutation. -/
theorem IsColumnCommutation.symm {G G' : Grid.Diagram n} (h : IsColumnCommutation G G') :
    IsColumnCommutation G' G := by
  obtain ⟨i, j, hij, h, hO, hX⟩ := h
  refine ⟨i, j, hij, ?_, ?_, ?_⟩
  · simpa [hO, hX] using Grid.Diagram.OnOneArc.symm (G.O_ne_X j) h
  · rw [hO, mul_assoc, swap_mul_self, mul_one]
  · rw [hX, mul_assoc, swap_mul_self, mul_one]

/-- A commutation of planar grid diagrams is a column commutation of the two diagrams or of their
transposes. -/
theorem isColumnCommutation_of_isCommutation {G G' : Grid.Diagram n} (h : G.IsCommutation G') :
    IsColumnCommutation G G' ∨ IsColumnCommutation (transpose G) (transpose G') := by
  have next : ∀ i j : Fin n, i < j → (j : ℕ) ≤ i + 1 → finRotate n i = j := by
    intro i j hij hji
    obtain _ | n := n
    · exact i.elim0
    · rw [finRotate_of_lt (by have := j.isLt; have : (i : ℕ) < j := hij; omega)]
      exact Fin.ext (le_antisymm hij hji)
  rcases h with ⟨i, j, hij, hji, h, hO, hX⟩ | ⟨i, j, hij, hji, h, hO, hX⟩
  · exact Or.inl ⟨i, j, next i j hij hji, h, hO, hX⟩
  · refine Or.inr ⟨i, j, next i j hij hji, h, ?_, ?_⟩
    · change G'.O⁻¹ = G.O⁻¹ * swap i j
      rw [hO, mul_inv_rev, swap_inv]
    · change G'.X⁻¹ = G.X⁻¹ * swap i j
      rw [hX, mul_inv_rev, swap_inv]

/-- A column commutation is a commutation of planar grid diagrams, or it becomes one after its
first column has been moved to the far right. -/
theorem IsColumnCommutation.isCommutation_or {G G' : Grid.Diagram (n + 1)}
    (h : IsColumnCommutation G G') :
    G.IsCommutation G' ∨ ∃ H H', IsElementaryShift G H ∧ H.IsCommutation H' ∧
      IsElementaryShift H' G' := by
  obtain ⟨i, j, rfl, h, hO, hX⟩ := h
  by_cases hi : (i : ℕ) < n
  · left
    have hj := finRotate_of_lt hi
    refine Or.inl ⟨i, finRotate (n + 1) i, ?_, ?_, h, hO, hX⟩
    · rw [hj]; exact Nat.lt_succ_self _
    · rw [hj]
  · right
    obtain _ | n := n
    · exact (G.O_ne_X 0 (Fin.ext (by omega))).elim
    obtain ⟨H, hHO, hHX, hH⟩ := exists_isElementaryShift_column G
    have hp : finRotate (n + 2) ⟨n, by omega⟩ = i := by
      rw [finRotate_of_lt (Nat.lt_succ_self n)]
      exact Fin.ext (by have := i.isLt; simp only; omega)
    have hq : finRotate (n + 2) ⟨n, by omega⟩ = ⟨n + 1, by omega⟩ :=
      finRotate_of_lt (Nat.lt_succ_self n)
    have hs : finRotate (n + 2) * swap ⟨n, by omega⟩ ⟨n + 1, by omega⟩ * (finRotate (n + 2))⁻¹ =
        swap i (finRotate (n + 2) i) := by
      rw [← Equiv.swap_apply_apply, hp, ← hq, hp]
    refine ⟨H, ⟨H.O * swap ⟨n, by omega⟩ ⟨n + 1, by omega⟩, H.X * swap ⟨n, by omega⟩ ⟨n + 1, by omega⟩,
      fun _ => H.O_ne_X _⟩, hH, Or.inl ⟨⟨n, by omega⟩, ⟨n + 1, by omega⟩, ?_, ?_, ?_, rfl, rfl⟩,
      _, Or.inr rfl, Or.inl ⟨?_, ?_⟩⟩
    · exact Nat.lt_succ_self n
    · exact le_rfl
    · rw [hHO, hHX]
      simp only [Perm.mul_apply]
      rw [← hq, hp]
      exact h
    · change G'.O = H.O * swap _ _ * (finRotate (n + 2))⁻¹
      rw [hO, hHO, ← hs]; group
    · change G'.X = H.X * swap _ _ * (finRotate (n + 2))⁻¹
      rw [hX, hHX, ← hs]; group

end Published3.Grid
