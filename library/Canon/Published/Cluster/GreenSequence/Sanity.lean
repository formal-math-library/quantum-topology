/-
Tests for green mutation sequences.
-/
import Canon.Cluster.CoordinateSequence
import Canon.Published.Cluster.GreenSequence
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for green mutation sequences

The two maximal green sequences of one arrow, which go past the source first and last, and what
comes after them; a matrix that is only skew-symmetrizable; a repeated mutation is never green;
and the agreement with the c-vectors that the library attaches to a sequence of mutations.
-/

namespace Published.Cluster.GreenSequenceTests

open _root_.Cluster

variable {n : Type*} [DecidableEq n]

/-- For one arrow, from the vertex `1` to the vertex `0`, the source and then the sink is a green
sequence. -/
theorem arrow_source_first : IsGreenSequence !![0, 1; -1, 0] [(1 : Fin 2), 0] := by
  unfold IsGreenSequence
  decide

/-- For one arrow the sink, the source and the sink again is a green sequence. -/
theorem arrow_sink_first : IsGreenSequence !![0, 1; -1, 0] [(0 : Fin 2), 1, 0] := by
  unfold IsGreenSequence
  decide

/-- After the source and the sink of one arrow both vertices are red. -/
theorem not_arrow_source_first :
    ¬ IsGreenSequence !![0, 1; -1, 0] [(1 : Fin 2), 0, 1] ∧
      ¬ IsGreenSequence !![0, 1; -1, 0] [(1 : Fin 2), 0, 0] := by
  unfold IsGreenSequence
  decide

/-- After the sink, the source and the sink of one arrow both vertices are red. -/
theorem not_arrow_sink_first :
    ¬ IsGreenSequence !![0, 1; -1, 0] [(0 : Fin 2), 1, 0, 0] ∧
      ¬ IsGreenSequence !![0, 1; -1, 0] [(0 : Fin 2), 1, 0, 1] := by
  unfold IsGreenSequence
  decide

/-- In type `B₂` the long green sequence has four steps, and then both vertices are red. -/
theorem doubleArrow_sink_first :
    IsGreenSequence !![0, 1; -2, 0] [(0 : Fin 2), 1, 0, 1] ∧
      ¬ IsGreenSequence !![0, 1; -2, 0] [(0 : Fin 2), 1, 0, 1, 0] ∧
      ¬ IsGreenSequence !![0, 1; -2, 0] [(0 : Fin 2), 1, 0, 1, 1] := by
  unfold IsGreenSequence
  decide

/-- No mutation at all is a green sequence. -/
theorem isGreenSequence_nil (B : Matrix n n ℤ) : IsGreenSequence B [] :=
  fun t => t.elim0

/-- At the start every vertex is green. -/
theorem isGreenSequence_singleton (B : Matrix n n ℤ) (k : n) : IsGreenSequence B [k] := by
  intro t i
  by_cases h : i = k <;> simp [h]

/-- A mutation turns its vertex red, so it is not repeated at once. -/
theorem not_isGreenSequence_repeat (B : Matrix n n ℤ) (k : n) (ks : List n) :
    ¬ IsGreenSequence B (k :: k :: ks) := by
  intro h
  have := h ⟨1, by simp⟩ k
  simp [matrixMutation] at this

/-- A beginning of a green sequence is one. -/
theorem IsGreenSequence.of_append {B : Matrix n n ℤ} {ks ls : List n}
    (h : IsGreenSequence B (ks ++ ls)) : IsGreenSequence B ks := by
  intro t i
  have := h ⟨t, by rw [List.length_append]; omega⟩ i
  simpa [List.take_append_of_le_length t.2.le, List.getElem_append_left t.2] using this

/-- The mutation rule of integer matrices adds `|a| b` when `a` and `b` have one sign. -/
theorem half_eq (a b : ℤ) : (|b| * a + b * |a|) / 2 = if 0 < a * b then |a| * b else 0 := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, mul_comm b a, ← two_mul,
      Int.mul_ediv_cancel_left _ two_ne_zero]
    split_ifs with h
    · rfl
    · exact le_antisymm (not_lt.1 h) (mul_nonneg ha hb)
  · rw [if_neg (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos ha hb)), abs_of_nonneg ha,
      abs_of_nonpos hb, neg_mul, neg_add_cancel, Int.zero_ediv]
  · rw [if_neg (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg ha hb)), abs_of_nonpos ha,
      abs_of_nonneg hb, mul_neg, add_neg_cancel, Int.zero_ediv]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb,
      show -b * a + b * -a = 2 * (-a * b) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    split_ifs with h
    · rfl
    · rw [neg_mul, le_antisymm (not_lt.1 h) (mul_nonneg_of_nonpos_of_nonpos ha hb), neg_zero]

/-- The columns of the mutated framed matrix are the rows of the mutated matrix with principal
coefficients of the transposed exchange matrix. -/
theorem foldl_matrixMutation_eq (B : Matrix n n ℤ) (ks : List n) (x : n ⊕ n) (k : n) :
    ((ks.foldl (matrixMutation Sum.inl) (Matrix.fromRows B 1) x k : ℤ) : ℚ) =
      mutatedExchange (principalExtension fun a b => (B b a : ℚ)) (ks.map Sum.inl) (.inl k) x := by
  induction ks using List.reverseRecOn generalizing x k with
  | nil =>
    rcases x with i | i
    · simp [mutatedExchange, principalExtension]
    · simp [mutatedExchange, principalExtension, Matrix.one_apply, eq_comm]
  | append_singleton ks l ih =>
    rw [List.foldl_append, List.map_append, mutatedExchange, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [← mutatedExchange, CoordinateSeed.mutateExchange, ← ih, ← ih, ← ih, matrixMutation,
      Matrix.of_apply]
    by_cases hc : x = .inl l ∨ k = l
    · rw [if_pos hc, if_pos (by simpa [or_comm] using hc), Int.cast_neg]
    · rw [if_neg hc, if_neg (by simpa [or_comm] using hc), half_eq]
      split_ifs with h h' h'
      · push_cast
        rfl
      · exact absurd (by exact_mod_cast h) h'
      · exact absurd (by exact_mod_cast h') h
      · rw [add_zero]

/-- A sequence is green exactly if all the c-vectors along it are nonnegative. -/
theorem isGreenSequence_iff_cVectorsAlong (B : Matrix n n ℤ) (ks : List n) :
    IsGreenSequence B ks ↔ ∀ c ∈ cVectorsAlong (fun i j => (B i j : ℚ)) ks, 0 ≤ c := by
  have key (t : ℕ) (ht : t < ks.length) (i : n) :
      cVectors (fun a b => (B b a : ℚ)) (ks.take t) ks[t] i =
        (ks.take t).foldl (matrixMutation Sum.inl) (Matrix.fromRows B 1) (.inr i) ks[t] := by
    rw [cVectors, ← foldl_matrixMutation_eq, Int.floor_intCast]
  constructor
  · intro h c hc i
    obtain ⟨t, ht, rfl⟩ := List.mem_mapIdx.1 hc
    exact (h ⟨t, ht⟩ i).trans_eq (key t ht i).symm
  · intro h t i
    exact (h _ (List.mem_mapIdx.2 ⟨t, t.2, rfl⟩) i).trans_eq (key t t.2 i)

end Published.Cluster.GreenSequenceTests
