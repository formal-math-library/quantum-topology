import Canon.Lemmas.TopologicalTheories.Subfactor.FourSpokes.NoLeaf
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FourSpokeSizes
import Canon.Subfactor.SmallIndex.Proofs.NumberTheory.CyclotomicIndex

/-!
# Index up to `21 / 4`: the four spokes without a univalent branch are settled

The branch square at a stable quadruple point with three continuing branches leaves the depths of
`3333` and of `4442`, so the weeds with such a point are settled.

## Main results

* `FarTopology.Subfactor.settles_noLeafSpokes`: the states that pass the test are settled.
* `FarTopology.Subfactor.settles_fiveQuarterWeeds_noLeaf`: the eight weeds.
-/

open Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration

universe u

namespace FarTopology.Subfactor

/-- **Four spokes are settled**: a state that passes the test and, behind two to four chain
edges, is one of the listed ones is settled. -/
theorem settles_noLeafSpokes {r : ℕ} {t : List LevelUnits}
    (hs : Subf.noLeafSpokes r (chainState r ++ t) = true)
    (ht : r < 5 → (r, t) ∈ spokeStates) : Settles.{u} r (chainState r ++ t) := by
  intro 𝔄 _ _ _ _ L hst hR _ h5 h21 m c c' lv lv' _ hmr hc hc' _ h
  obtain ⟨rfl, b, hb, hsize⟩ := Subf.sizes_of_noLeafSpokes hst h5 h21 (fun hfin => by
    obtain ⟨K, _, _, _, P, Q, -, hidx, hPQ⟩ := hR
    exact sq_modulus_mem_maxCyclotomic hPQ hidx hfin) hmr hc hc' h hs
  obtain ⟨hr, rfl⟩ : r < 5 ∧ b = spokeSizes r := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by norm_num, rfl⟩
  exact exists_shape_of_spokeSizes hst hR h5 h21 (ht hr) (hc.mono (by omega))
    (hc'.mono (by omega)) h hsize

/-- The eight weeds with a stable quadruple point and no univalent branch are settled. -/
theorem settles_fiveQuarterWeeds_noLeaf :
    (∀ i ∈ [2, 4], Settles.{u} 2 (chainState 2 ++ Subf.fiveQuarterWeedsTwo.getD i [])) ∧
    (∀ i ∈ [25, 26], Settles.{u} 3 (chainState 3 ++ Subf.fiveQuarterWeedsThree.getD i [])) ∧
    (∀ i ∈ [2, 4], Settles.{u} 4 (chainState 4 ++ Subf.fiveQuarterWeedsFour.getD i [])) ∧
    ∀ i ∈ [25, 26], Settles.{u} 5 (chainState 5 ++ Subf.fiveQuarterWeedsFive.getD i []) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    refine settles_noLeafSpokes (by decide +kernel) ?_
  all_goals intro h
  all_goals first
    | omega
    | simp [spokeStates]

end FarTopology.Subfactor
