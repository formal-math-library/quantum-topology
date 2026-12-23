import Canon.Lemmas.Links2.PointedGraph.Levels
import Canon.PrincipalGraph.Dynkin
import Canon.PrincipalGraph.Haagerup
import Canon.Published2.PointedGraph.Stable
import Canon.SmallIndexSubfactors.StableAtDepth

/-!
# Tests for the stability of a pointed graph at a depth

Both graphs of the Haagerup pair are computed, with a graph that merges and one that has a double
edge.  A graph whose depths are known is stable exactly when it is so in the sense of
`SmallIndexSubfactors.IsStableAtDepth`, which takes the depths as a function.
-/

namespace Published2.PointedGraph.StableSanity

universe u

variable {V : Type u}

/-- Property. For a graph whose depths are given by a function, stability is the notion for graphs
with a depth function. -/
theorem iff_isStableAtDepth (G : PointedGraph V) (d : V → ℕ) (h : ∀ v, depth G v = d v) (n : ℕ) :
    IsStableAt G n ↔ SmallIndexSubfactors.IsStableAtDepth G.adj d n := by
  have h1 (v : V) : depth G v = n ↔ d v = n := by
    rw [h, Nat.cast_inj]
  have h2 (v : V) : depth G v = n + 1 ↔ d v = n + 1 := by
    rw [h, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj]
  constructor
  · rintro ⟨hs, hm, ha⟩ v v' w w' hv hv' hw hw' e e'
    rw [← h1] at hv hv'
    rw [← h2] at hw hw'
    have h3 := ha v w hv hw
    refine ⟨⟨?_, ?_⟩, by omega⟩
    · rintro rfl
      exact hs v w w' hv hw hw' e e'
    · rintro rfl
      exact hm v v' w hv hv' hw e e'
  · intro H
    refine ⟨fun v w w' hv hw hw' e e' => ?_, fun v v' w hv hv' hw e e' => ?_, fun v w hv hw => ?_⟩
    · exact (H v v w w' ((h1 v).1 hv) ((h1 v).1 hv) ((h2 w).1 hw) ((h2 w').1 hw') e e').1.1 rfl
    · exact (H v v' w w ((h1 v).1 hv) ((h1 v').1 hv') ((h2 w).1 hw) ((h2 w).1 hw) e e').1.2 rfl
    · by_cases e : G.adj v w = 0
      · omega
      · exact (H v v w w ((h1 v).1 hv) ((h1 v).1 hv) ((h2 w).1 hw) ((h2 w).1 hw) e e).2.le

/-- A sum of natural numbers is at most one when each of them is and at most one of them is not
zero. -/
theorem sum_le_one_iff (s : Finset V) (a : V → ℕ) : ∑ v ∈ s, a v ≤ 1 ↔
    (∀ v ∈ s, a v ≤ 1) ∧ ∀ v ∈ s, ∀ w ∈ s, a v ≠ 0 → a w ≠ 0 → v = w := by
  classical
  constructor
  · refine fun h => ⟨fun v hv => (Finset.single_le_sum_of_canonicallyOrdered hv).trans h,
      fun v hv w hw hav haw => ?_⟩
    by_contra hvw
    have h1 := Finset.sum_pair (f := a) hvw
    have h2 : ∑ x ∈ {v, w}, a x ≤ ∑ x ∈ s, a x :=
      Finset.sum_le_sum_of_subset (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw))
    omega
  · rintro ⟨h1, h2⟩
    by_cases h : ∃ v ∈ s, a v ≠ 0
    · obtain ⟨v, hv, hav⟩ := h
      rw [Finset.sum_eq_single_of_mem v hv fun w hw hwv => by_contra fun haw =>
        hwv (h2 w hw v hv haw hav)]
      exact h1 v hv
    · push Not at h
      rw [Finset.sum_eq_zero h]
      exact zero_le_one

/-- Property. In a finite graph stability at depth `n` bounds two numbers of edges by one: the
number of edges from each vertex of depth `n` to depth `n + 1`, and the number of edges from each
vertex of depth `n + 1` back to depth `n`. -/
theorem iff_sum_le_one [Fintype V] {G : PointedGraph V} {l : V → ℕ} (h : IsLevel G l) (n : ℕ) :
    IsStableAt G n ↔ (∀ v, l v = n → ∑ w with l w = n + 1, G.adj v w ≤ 1) ∧
      ∀ w, l w = n + 1 → ∑ v with l v = n, G.adj v w ≤ 1 := by
  have h1 (v : V) : depth G v = n ↔ l v = n := by
    rw [h.depth_eq, Nat.cast_inj]
  have h2 (v : V) : depth G v = n + 1 ↔ l v = n + 1 := by
    rw [h.depth_eq, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj]
  simp only [sum_le_one_iff, Finset.mem_filter_univ, ← h1, ← h2]
  exact ⟨fun H => ⟨fun v hv => ⟨fun w hw => H.adj_le_one v w hv hw,
      fun w hw w' hw' => H.not_split v w w' hv hw hw'⟩,
    fun w hw => ⟨fun v hv => H.adj_le_one v w hv hw,
      fun v hv v' hv' => H.not_merge v v' w hv hv' hw⟩⟩,
    fun H => ⟨fun v w w' hv hw hw' => (H.1 v hv).2 w hw w' hw',
      fun v v' w hv hv' hw => (H.2 w hw).2 v hv v' hv',
      fun v w hv hw => (H.1 v hv).1 w hw⟩⟩

/-! ### Examples -/

/-- Example. The first graph of the Haagerup pair splits between the depths `3` and `4` and is
stable at every other depth. -/
theorem haagerup_iff (n : ℕ) : IsStableAt PointedGraph.haagerup n ↔ n ≠ 3 := by
  rw [iff_sum_le_one (l := ![0, 1, 2, 3, 4, 5, 6, 4, 5, 6]) ⟨rfl, by decide, by decide⟩]
  constructor
  · rintro ⟨h, -⟩ rfl
    exact absurd (h 3 rfl) (by decide)
  · refine fun hn => ⟨fun v hv => ?_, fun w hw => ?_⟩
    · subst hv
      revert v
      decide
    · obtain rfl := Nat.eq_sub_of_add_eq hw.symm
      revert w
      decide

/-- Example. The second graph of the Haagerup pair splits after the depths `3` and `4` and is stable
at every other depth. -/
theorem haagerupDual_iff (n : ℕ) : IsStableAt PointedGraph.haagerupDual n ↔ n ≠ 3 ∧ n ≠ 4 := by
  rw [iff_sum_le_one (l := ![0, 1, 2, 3, 4, 4, 5, 5]) ⟨rfl, by decide, by decide⟩]
  constructor
  · refine fun h => ⟨?_, ?_⟩
    · rintro rfl
      exact absurd (h.1 3 rfl) (by decide)
    · rintro rfl
      exact absurd (h.1 4 rfl) (by decide)
  · refine fun hn => ⟨fun v hv => ?_, fun w hw => ?_⟩
    · subst hv
      revert v
      decide
    · obtain rfl := Nat.eq_sub_of_add_eq hw.symm
      revert w
      decide

/-- Non-example. The cycle of length four merges: its two vertices of depth `1` are joined to the
same vertex of depth `2`. -/
theorem not_affineDynkinA_three : ¬ IsStableAt (PointedGraph.affineDynkinA 3) 1 := by
  rw [iff_sum_le_one (l := ![0, 1, 2, 1]) ⟨rfl, by decide, by decide⟩]
  exact fun h => absurd (h.2 2 rfl) (by decide)

/-- Non-example. Two vertices joined by a double edge form a graph that is not stable at depth `0`,
though it neither splits nor merges. -/
theorem not_affineDynkinA_one : ¬ IsStableAt (PointedGraph.affineDynkinA 1) 0 := by
  rw [iff_sum_le_one (l := ![0, 1]) ⟨rfl, by decide, by decide⟩]
  exact fun h => absurd (h.1 0 rfl) (by decide)

end Published2.PointedGraph.StableSanity
