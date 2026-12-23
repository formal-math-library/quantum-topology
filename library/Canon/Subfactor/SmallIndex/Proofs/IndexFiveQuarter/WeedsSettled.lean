import Canon.Lemmas.TopologicalTheories.Subfactor.FourSpokes.OneLeaf
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedTenThreeFourDead
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FourSpokesSettled
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.Residual
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.WeedTenThreeSix

/-!
# Index up to `21 / 4`: the weeds are settled

The weeds at which the search stops are impossible or have one of the seven shapes: the tests of
`weedKilled`, the four spokes, and W10.3 and W10.4 behind three and five chain edges leave none.

## Main results

* `FarTopology.Subfactor.settles_fiveQuarterWeedsTwo`,
  `FarTopology.Subfactor.settles_fiveQuarterWeedsThree`,
  `FarTopology.Subfactor.settles_fiveQuarterWeedsFour`,
  `FarTopology.Subfactor.settles_fiveQuarterWeedsFive`: the weeds behind two to five chain edges.
-/

open Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration

universe u

namespace FarTopology.Subfactor

/-- Four spokes with one univalent branch on both sides are settled. -/
theorem settles_oneLeafSpokes {r : ℕ} {s : List LevelUnits}
    (hs : Subf.oneLeafSpokesDead r s = true) : Settles.{u} r s :=
  settles_of_false fun _ _ _ _ _ _ hst hR h5 h21 _ _ _ _ _ _ _ hc hc' _ h =>
    Subf.false_of_oneLeafSpokesDead hst h5 h21 (fun hfin => by
      obtain ⟨K, _, _, _, P, Q, -, hidx, hPQ⟩ := hR
      exact sq_modulus_mem_maxCyclotomic hPQ hidx hfin) hc hc' h hs

/-- The weeds of a list are settled when the tests accept all but those at the positions in `I`
and these are settled. -/
theorem settles_weeds_of_tests {r : ℕ} {l : List (List LevelUnits)} {I : List ℕ}
    (hall : ∀ t ∈ l, weedKilled r (chainState r ++ t) = false →
      Subf.oneLeafSpokesDead r (chainState r ++ t) = true ∨ t ∈ I.map (l.getD · []))
    (hI : ∀ i ∈ I, Settles.{u} r (chainState r ++ l.getD i [])) {t : List LevelUnits}
    (ht : t ∈ l) (hk : weedKilled r (chainState r ++ t) = false) :
    Settles.{u} r (chainState r ++ t) := by
  rcases hall t ht hk with h | h
  · exact settles_oneLeafSpokes h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact hI i hi

/-- The weeds at these positions behind three chain edges have the tails of W10.3 and W10.4. -/
theorem weedTenThreeTails_three : ([9, 10, 11, 12] : List ℕ).all (fun i =>
    Subf.weedTenThreeTails.any fun t =>
      hasTail 3 t (chainState 3 ++ Subf.fiveQuarterWeedsThree.getD i []) ||
        hasTail 3 (t.map LevelUnits.exchange)
          (chainState 3 ++ Subf.fiveQuarterWeedsThree.getD i [])) = true := by
  decide +kernel

/-- **The weeds behind two chain edges are settled.** -/
theorem settles_fiveQuarterWeedsTwo {t : List LevelUnits} (ht : t ∈ Subf.fiveQuarterWeedsTwo)
    (hk : weedKilled 2 (chainState 2 ++ t) = false) : Settles.{u} 2 (chainState 2 ++ t) :=
  settles_weeds_of_tests (I := [2, 4]) (by decide +kernel) settles_fiveQuarterWeeds_noLeaf.1 ht hk

/-- **The weeds behind three chain edges are settled.** -/
theorem settles_fiveQuarterWeedsThree {t : List LevelUnits} (ht : t ∈ Subf.fiveQuarterWeedsThree)
    (hk : weedKilled 3 (chainState 3 ++ t) = false) : Settles.{u} 3 (chainState 3 ++ t) :=
  settles_weeds_of_tests (I := [9, 10, 11, 12] ++ [25, 26]) (by decide +kernel)
    (fun i hi => (List.mem_append.1 hi).elim
      (fun hi => settles_of_false fun _ _ _ _ _ _ hst _ h5 h21 m _ _ _ _ _ hmr hc hc' _ h =>
        Subf.false_of_weedTenThreeTails_four hst h5 h21 (by omega) hc hc' h
          (List.all_eq_true.1 weedTenThreeTails_three i hi))
      (settles_fiveQuarterWeeds_noLeaf.2.1 i)) ht hk

/-- **The weeds behind four chain edges are settled.** -/
theorem settles_fiveQuarterWeedsFour {t : List LevelUnits} (ht : t ∈ Subf.fiveQuarterWeedsFour)
    (hk : weedKilled 4 (chainState 4 ++ t) = false) : Settles.{u} 4 (chainState 4 ++ t) :=
  settles_weeds_of_tests (I := [2, 4]) (by decide +kernel) settles_fiveQuarterWeeds_noLeaf.2.2.1
    ht hk

/-- **The weeds behind five chain edges are settled.** -/
theorem settles_fiveQuarterWeedsFive
    {t : List LevelUnits} (ht : t ∈ Subf.fiveQuarterWeedsFive)
    (hk : weedKilled 5 (chainState 5 ++ t) = false) : Settles.{u} 5 (chainState 5 ++ t) :=
  settles_weeds_of_tests (I := [9, 10, 11, 12] ++ [25, 26]) (by decide +kernel)
    (fun i hi => (List.mem_append.1 hi).elim
      (fun h => settles_weedTenThreeStates _ (List.mem_map.2 ⟨i, h, rfl⟩))
      (settles_fiveQuarterWeeds_noLeaf.2.2.2 i)) ht hk

end FarTopology.Subfactor
