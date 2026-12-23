import Canon.Published2.BorderedKnot.IdempotentState

/-!
# Tests of the relations between idempotent states

* The complement holds exactly the other intervals, the complement of the complement is the state
  itself, and the complement of `{0, 2}` among `0, …, 3` is `{1, 3}`.
* States are close enough exactly if their counts of intervals from a point on interlace, and
  exactly if some pure element of the algebra of the slice leads from one to the other.
* `{0, 1}` and `{1, 2}` are close enough, `{0}` and `{2}` are far.
-/

namespace Published2.BorderedKnot.IdempotentStateSanity

open _root_.BorderedKnot SliceState

variable {m k : ℕ}

theorem mem_complement (x : IdemState m k) (i : ℕ) :
    i ∈ (complement x).1 ↔ i ≤ m ∧ i ∉ x.1 := by
  simp [complement]

theorem complement_complement (x : IdemState m k) : (complement (complement x)).1 = x.1 := by
  ext i
  simp only [mem_complement, not_and, not_not]
  exact ⟨fun h => h.2 h.1, fun h => ⟨x.le i h, fun _ => h⟩⟩

theorem complement_example :
    (complement ⟨{0, 2}, by decide⟩ : IdemState 3 (3 + 1 - 2)).1 = {1, 3} := by
  decide

theorem countFrom_eq (x : IdemState m k) (t : ℕ) :
    countFrom x.1 t = (Finset.univ.filter fun i => t ≤ x.1.orderEmbOfFin x.card i).card := by
  rw [countFrom]
  conv_lhs => rw [← x.1.map_orderEmbOfFin_univ x.card]
  rw [Finset.filter_map, Finset.card_map]
  rfl

theorem countFrom_le_iff (x y : IdemState m k) :
    (∀ a, countFrom x.1 (a + 1) ≤ countFrom y.1 a) ↔
      ∀ i, x.1.orderEmbOfFin x.card i ≤ y.1.orderEmbOfFin y.card i + 1 := by
  simp only [countFrom_eq, Nat.cast_le]
  refine ⟨fun h i => ?_, fun h a => Finset.card_le_card fun i hi => ?_⟩
  · by_contra hi
    refine absurd (h (y.1.orderEmbOfFin y.card i + 1)) (not_le.2 (Finset.card_lt_card ?_))
    refine (Finset.ssubset_iff_of_subset fun j hj => ?_).2 ⟨i, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hij : i < j := (y.1.orderEmbOfFin y.card).lt_iff_lt.1 (by omega)
      have := (x.1.orderEmbOfFin x.card).lt_iff_lt.2 hij
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · simp
  · have := h i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega

theorem isCloseEnough_iff_close (x y : IdemState m k) :
    IsCloseEnough x y ↔ Close x.1 y.1 := by
  unfold Close
  rw [forall_and, countFrom_le_iff, countFrom_le_iff, ← forall_and]
  exact forall_congr' fun i => by rw [abs_le]; omega

theorem isCloseEnough_iff_exists (S : Finset ℕ) (x y : IdemState m k) :
    IsCloseEnough x y ↔ ∃ p : PureElement m k S, p.left = x ∧ p.right = y := by
  rw [isCloseEnough_iff_close]
  refine ⟨fun h => ⟨⟨x, y, fun t => (countFrom x.1 t - countFrom y.1 t).natAbs, ∅, fun t => ?_,
    fun t => ?_, fun t ht => ?_, Finset.empty_subset _, ?_⟩, rfl, rfl⟩, ?_⟩
  · simp
  · rw [Int.natCast_natAbs, Int.even_iff]
    rcases abs_cases (countFrom x.1 t - countFrom y.1 t) with h | h <;> omega
  · obtain rfl | ht := ht
    · simp [countFrom_zero, x.card, y.card]
    · simp [countFrom_of_bound x.le ht, countFrom_of_bound y.le ht]
  · rintro (h1 | ⟨i, j, hij, -, -, -, h1⟩)
    · exact h1 h
    · have := h1 j hij le_rfl
      simp [this.1] at this
  · rintro ⟨p, rfl, rfl⟩
    exact by_contra fun h => p.not_vanishes (Or.inl h)

theorem examples : IsCloseEnough (⟨{0, 1}, by decide⟩ : IdemState 2 2) ⟨{1, 2}, by decide⟩ ∧
    ¬ IsCloseEnough (⟨{0}, by decide⟩ : IdemState 2 1) ⟨{2}, by decide⟩ := by
  refine ⟨?_, fun h => by simpa using h 0⟩
  rw [isCloseEnough_iff_close]
  intro a
  simp only [countFrom, Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp <;> omega

end Published2.BorderedKnot.IdempotentStateSanity
