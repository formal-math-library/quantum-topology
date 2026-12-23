import Canon.Lemmas.Links3.BingWhitehead.MixedSequence
import Canon.Lemmas.Links3.BingWhitehead.Sequence
import Canon.Published3.BingWhitehead.Sequence

/-!
# Defining sequences of Bing–Whitehead decompositions: tests

Every sequence of kinds has a defining sequence in the solid torus, and a constant sequence of sets
is not one.  The sets of a defining sequence are compact with finitely many components.  The
defining sequences that begin with a solid torus are the mixed Bing–Whitehead sequences of
`TopologicalFour`.  No set is a standard double of both kinds.  The weights are computed for
sequences with unbounded and with bounded weights.
-/

noncomputable section

namespace Published3.BingWhitehead

open Metric Topology

/-! ### Standard doubles -/

/-- The union of the two tori of the simple ramified Bing double is a standard double. -/
theorem isStandardDouble_bing :
    IsStandardDouble true (ramifiedBing 1 (0, 0) ∪ ramifiedBing 1 (0, 1)) := by
  refine ⟨1, one_ne_zero, ?_⟩
  ext x
  simp [Fin.exists_fin_two]

/-- No set is a standard double of both kinds. -/
theorem not_isStandardDouble_both (S : Set (Circle × closedBall (0 : ℂ) 1)) :
    ¬ (IsStandardDouble true S ∧ IsStandardDouble false S) :=
  fun h => h.1.not_false h.2

/-- A standard double is not empty. -/
theorem not_isStandardDouble_empty (b : Bool) : ¬ IsStandardDouble b ∅ := by
  intro h
  obtain ⟨-, ι, -, ⟨i⟩, e, -, h⟩ := h.exists_eq
  have h1 : e i (1, ⟨0, by simp⟩) ∈ ⋃ i, Set.range (e i) := Set.mem_iUnion.2 ⟨i, _, rfl⟩
  rwa [← h] at h1

/-! ### Defining sequences -/

/-- Every sequence of kinds has a defining sequence that starts with the solid torus. -/
theorem exists_defining (k : ℕ → Bool) :
    ∃ M : ℕ → Set (Circle × closedBall (0 : ℂ) 1), M 0 = Set.univ ∧ IsDefiningSequence k M :=
  exists_isDefiningSequence k

/-- In a Hausdorff space the defining sequences that begin with a solid torus are the mixed
Bing–Whitehead sequences of `TopologicalFour`, whose word lists the Whitehead stages. -/
theorem isDefiningSequence_iff_mixed {X : Type*} [TopologicalSpace X] [T2Space X] {k : ℕ → Bool}
    {M : ℕ → Set X} : TopologicalFour.IsMixedBingWhitehead (fun n => !k n) M ↔
      IsDefiningSequence k M ∧
        ∃ f : Circle × closedBall (0 : ℂ) 1 → X, IsEmbedding f ∧ Set.range f = M 0 :=
  isMixedBingWhitehead_iff

/-- The constant sequence is not a defining sequence: the next set does not meet the boundary. -/
theorem not_isDefiningSequence_const (k : ℕ → Bool) :
    ¬ IsDefiningSequence k fun _ => (Set.univ : Set (Circle × closedBall (0 : ℂ) 1)) := by
  intro h
  obtain ⟨e, -, -, he⟩ := h.exists_isStandardDouble 0 (1, ⟨0, by simp⟩) (Set.mem_univ _)
  have h1 := he.exists_eq.1 (1, ⟨1, by simp⟩) (Set.mem_univ _)
  simp at h1

section

variable {X : Type*} [TopologicalSpace X] {k : ℕ → Bool} {M : ℕ → Set X}

/-- All sets of a defining sequence have finitely many components. -/
theorem finite_components (h : IsDefiningSequence k M) (n : ℕ) :
    ((fun x => connectedComponentIn (M n) x) '' M n).Finite :=
  h.finite n

/-- All sets of a defining sequence are compact. -/
theorem isCompact_defining (h : IsDefiningSequence k M) (n : ℕ) : IsCompact (M n) :=
  h.isCompact n

/-- A defining sequence without its first set is a defining sequence. -/
theorem isDefiningSequence_shift (h : IsDefiningSequence k M) :
    IsDefiningSequence (fun n => k (n + 1)) fun n => M (n + 1) :=
  ⟨h.finite 1, fun _ _ hmn => h.antitone (Nat.succ_le_succ hmn),
    fun n => h.exists_isStandardDouble (n + 1)⟩

end

/-! ### The weights -/

/-- When `w` Whitehead stages are followed by Bing stages only, each of these counts `2 ^ (-w)`. -/
theorem bingWeight_whitehead_bing (w m : ℕ) :
    bingWeight (fun i => if i < w then false else true) (w + m) = m / 2 ^ w := by
  induction m with
  | zero =>
    rw [add_zero, bingWeight, Finset.filter_false_of_mem, Finset.sum_empty, Nat.cast_zero, zero_div]
    intro i hi
    simp [Finset.mem_range.1 hi]
  | succ m ih =>
    have h : {j ∈ Finset.range (w + m) | (if j < w then false else true) = false} =
        Finset.range w := by
      ext j
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      split_ifs with h <;> simp [h]
      omega
    have h' : ¬ w + m < w := by omega
    rw [← add_assoc, bingWeight_succ, ih, h, if_neg h', if_pos rfl, Finset.card_range,
      one_div_pow]
    push_cast
    ring

/-- With Bing and Whitehead stages in turn the weights are bounded: they are the partial sums of the
geometric series. -/
theorem bingWeight_alternating (m : ℕ) :
    bingWeight (fun i => if Even i then true else false) (2 * m) = 2 - 2 / 2 ^ m := by
  have h : ∀ m : ℕ, {j ∈ Finset.range (2 * m) | (if Even j then true else false) =
      false}.card = m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [mul_add, mul_one, card_whitehead_succ, card_whitehead_succ, ih]
      simp
  induction m with
  | zero => norm_num [bingWeight]
  | succ m ih =>
    have h1 : Even (2 * m) := even_two_mul m
    have h2 : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.2 h1.add_one
    rw [mul_add, mul_one, bingWeight_succ, bingWeight_succ, ih, h, if_pos h1, if_pos rfl, if_neg h2,
      if_neg Bool.false_ne_true, one_div_pow, pow_succ]
    field_simp
    ring

end Published3.BingWhitehead

end
