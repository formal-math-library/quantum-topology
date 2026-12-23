import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.Settled

/-!
# Index up to `21 / 4`: the lists of the search

The states at which the search stops are weeds, long tails and finished states.  The tails are
impossible, as are the weeds that `weedKilled` accepts, and the finished states with one of the
seven shapes behind fewer than four chain edges are settled; so all are settled when the other
weeds and finished states are.

## Main results

* `FarTopology.Subfactor.settles_residual`: from the other weeds and finished states to all.
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration

universe u

namespace FarTopology.Subfactor

/-- The weeds of a list are settled when those that the tests leave are. -/
theorem settles_weeds {r : ℕ} {l : List (List LevelUnits)}
    (h : ∀ t ∈ l, weedKilled r (chainState r ++ t) = false → Settles.{u} r (chainState r ++ t))
    {t : List LevelUnits} (ht : t ∈ l) : Settles.{u} r (chainState r ++ t) := by
  by_cases hk : weedKilled r (chainState r ++ t) = true
  · exact settles_of_weedKilled hk
  · exact h t ht (by simpa using hk)

/-- The finished states of a list behind fewer than four chain edges are settled when those
without one of the shapes are. -/
theorem settles_finished {r : ℕ} (hr : r < 4) {l : List (List LevelUnits)}
    (h : ∀ t ∈ l, fiveQuarterShape (chainState r ++ t) = false →
      Settles.{u} r (chainState r ++ t))
    {t : List LevelUnits} (ht : t ∈ l) : Settles.{u} r (chainState r ++ t) := by
  by_cases hk : fiveQuarterShape (chainState r ++ t) = true
  · exact settles_of_shape hr hk
  · exact h t ht (by simpa using hk)

/-- **All states at which the search stops are settled**, given the weeds that the tests leave
and the finished states. -/
theorem settles_residual
    (hw2 : ∀ t ∈ Subf.fiveQuarterWeedsTwo, weedKilled 2 (chainState 2 ++ t) = false →
      Settles.{u} 2 (chainState 2 ++ t))
    (hw3 : ∀ t ∈ Subf.fiveQuarterWeedsThree, weedKilled 3 (chainState 3 ++ t) = false →
      Settles.{u} 3 (chainState 3 ++ t))
    (hw4 : ∀ t ∈ Subf.fiveQuarterWeedsFour, weedKilled 4 (chainState 4 ++ t) = false →
      Settles.{u} 4 (chainState 4 ++ t))
    (hw5 : ∀ t ∈ Subf.fiveQuarterWeedsFive, weedKilled 5 (chainState 5 ++ t) = false →
      Settles.{u} 5 (chainState 5 ++ t))
    (hf2 : ∀ t ∈ Subf.fiveQuarterFinishedTwo, fiveQuarterShape (chainState 2 ++ t) = false →
      Settles.{u} 2 (chainState 2 ++ t))
    (hf3 : ∀ t ∈ Subf.fiveQuarterFinishedThree, fiveQuarterShape (chainState 3 ++ t) = false →
      Settles.{u} 3 (chainState 3 ++ t))
    (hf4 : ∀ t ∈ Subf.fiveQuarterFinishedFour, Settles.{u} 4 (chainState 4 ++ t))
    (hf5 : ∀ t ∈ Subf.fiveQuarterFinishedFive, Settles.{u} 5 (chainState 5 ++ t)) :
    ∀ r ∈ List.range' 2 4, ∀ s ∈ fiveQuarterResidual r, Settles.{u} r s := by
  intro r hr s hs
  obtain ⟨hr2, hr6⟩ := List.mem_range'_1.1 hr
  rcases (by omega : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with rfl | rfl | rfl | rfl
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1
      (show s ∈ (Subf.fiveQuarterWeedsTwo ++ Subf.fiveQuarterTailsTwo ++
        Subf.fiveQuarterFinishedTwo).map fun t => chainState 2 ++ t from hs)
    rcases List.mem_append.1 ht with ht | ht
    · rcases List.mem_append.1 ht with ht | ht
      · exact settles_weeds hw2 ht
      · exact settles_tailsTwo _ (List.mem_map.2 ⟨t, ht, rfl⟩)
    · exact settles_finished (by norm_num) hf2 ht
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1
      (show s ∈ (Subf.fiveQuarterWeedsThree ++ Subf.fiveQuarterTailsThree ++
        Subf.fiveQuarterFinishedThree).map fun t => chainState 3 ++ t from hs)
    rcases List.mem_append.1 ht with ht | ht
    · rcases List.mem_append.1 ht with ht | ht
      · exact settles_weeds hw3 ht
      · exact settles_tailsThree _ (List.mem_map.2 ⟨t, ht, rfl⟩)
    · exact settles_finished (by norm_num) hf3 ht
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1
      (show s ∈ (Subf.fiveQuarterWeedsFour ++ Subf.fiveQuarterFinishedFour).map
        fun t => chainState 4 ++ t from hs)
    rcases List.mem_append.1 ht with ht | ht
    · exact settles_weeds hw4 ht
    · exact hf4 t ht
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1
      (show s ∈ (Subf.fiveQuarterWeedsFive ++ Subf.fiveQuarterTailsFive ++
        Subf.fiveQuarterFinishedFive).map fun t => chainState 5 ++ t from hs)
    rcases List.mem_append.1 ht with ht | ht
    · rcases List.mem_append.1 ht with ht | ht
      · exact settles_weeds hw5 ht
      · exact settles_tailsFive _ (List.mem_map.2 ⟨t, ht, rfl⟩)
    · exact hf5 t ht

end FarTopology.Subfactor
