import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedTenThree
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedTenThreeTail
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.Settled
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.WeedTenThreeCertificates
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.WeedTenThreeClosed

/-!
# Index up to `21 / 4`: W10.3 and W10.4 behind five chain edges are settled

From branch depth eight on these weeds are impossible. At branch depth six both graphs are stable
above depth eight, so the weights drop there and the tail ends before depth thirteen. The search
then stops at the closed graphs: with a short tail the products by an even vertex have no natural
solution, and the longest tail has a forbidden formal codegree.

## Main definitions

* `FarTopology.Subfactor.weedTenThreeStates`: the four weeds behind five chain edges.
* `FarTopology.Subfactor.weedTenThreeTable`: the states of the search above them.
* `FarTopology.Subfactor.weedTenThreeShortRows`: the closed graphs with a short tail.
* `FarTopology.Subfactor.weedTenThreeLeaf`: the impossible leaves.

## Main results

* `FarTopology.Subfactor.settles_weedTenThreeStates`
-/

open Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration

universe u

namespace FarTopology.Subfactor

/-- W10.3 and W10.4 behind five chain edges, in both orders of the graphs. -/
def weedTenThreeStates : List (List LevelUnits) :=
  [9, 10, 11, 12].map fun i => chainState 5 ++ Subf.fiveQuarterWeedsFive.getD i []

/-- The states above them with a simple tail up to depth twelve. -/
def weedTenThreeTable : List (List LevelUnits) :=
  weedTenThreeStates.flatMap fun s =>
    [[], [.even [Sum.inl [1]] [Sum.inl [1]]],
      [.even [Sum.inl [1]] [Sum.inl [1]], .odd [([1], [1])]],
      [.even [Sum.inl [1]] [Sum.inl [1]], .odd [([1], [1])],
        .even [Sum.inl [1]] [Sum.inl [1]]]].map fun t => s ++ t

/-- The rows of the left graphs of the weeds closed at depth nine, ten or eleven. -/
def weedTenThreeShortRows : List (List (List (List ℕ))) :=
  weedTenThreeStates.flatMap fun s =>
    [[.even [] []], [.even [Sum.inl [1]] [Sum.inl [1]], .odd []],
      [.even [Sum.inl [1]] [Sum.inl [1]], .odd [([1], [1])], .even [] []]].map fun t =>
        (s ++ t).map LevelUnits.leftRows

/-- The test that both graphs of a state have a vertex at depth thirteen. -/
def reachesThirteen (s : List LevelUnits) : Bool :=
  !(s.getD 12 (.even [] [])).leftRows.isEmpty && !(s.getD 12 (.even [] [])).rightRows.isEmpty

/-- A leaf above W10.3 or W10.4 behind five chain edges. -/
noncomputable def weedTenThreeLeaf (s : List LevelUnits) : Bool :=
  stableBreakDead 5 s || reachesThirteen s ||
    weedTenThreeShortRows.contains (s.map LevelUnits.leftRows) || weedTenThreeClosed s

set_option maxHeartbeats 1000000 in -- the kernel runs the search above sixteen states
/-- The search above the weeds stops at the leaves. -/
private theorem weedTenThree_closes :
    closesWith 5 (searchFilters 5251 1000) weedTenThreeLeaf weedTenThreeTable = true := by
  decide +kernel

/-- The closed weeds with a short tail have certificates, in the same order. -/
private theorem weedTenThreeShortRows_killed :
    List.zipWith finishedProductKill weedTenThreeShortRows weedTenThreeCertificates =
      List.replicate weedTenThreeShortRows.length true := by
  decide +kernel

/-- The weeds pass the test of the deep translates and have a stable step at
depth eight; one of their graphs is that with the univalent branch. -/
private theorem weedTenThreeStates_spec : weedTenThreeStates.all (fun s =>
    Subf.weedTenThreeDead 2 5 s &&
      (stableSteps 5 s).contains 8 &&
      [LevelUnits.leftRows, LevelUnits.rightRows].any fun f =>
        decide ((s.map f).drop 5 = [[[1], [1]], [[0, 1], [0, 1]],
          [[0, 1], [0, 1], [1, 0], [1, 0]], [[0, 1, 0, 0]]]) ||
        decide ((s.map f).drop 5 = [[[1], [1]], [[0, 1], [0, 1]],
          [[0, 1], [0, 1], [1, 0], [1, 0]], [[0, 0, 0, 1]]])) = true := by
  decide +kernel

/-- In a graph with the rows of the weed with the univalent branch and a drop above depth eight
no vertex has depth thirteen. -/
private theorem depth_ne_thirteen_of_rows {V : Type*} {G : WGraph V} {d p : ℝ} (g : G.IsGraded d)
    (hd : 0 < d) (h5 : 5 < d ^ 2) (h21 : d ^ 2 ≤ 21 / 4) (hp : 0 < p) (hp1 : p < 1)
    (hroot : p + p⁻¹ = d) (hdrop : ∀ k, 8 ≤ k → HasDropAt G p k) {c : ℕ → V}
    (hc : G.IsChainOf 6 c) {lv : ℕ → List V} {T : List (List (List ℕ))}
    (hlv : ∀ i, i ≤ T.length → IsLevelList G i (lv i))
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow G (lv i)))
    (hT : T.drop 5 = [[[1], [1]], [[0, 1], [0, 1]], [[0, 1], [0, 1], [1, 0], [1, 0]],
        [[0, 1, 0, 0]]] ∨
      T.drop 5 = [[[1], [1]], [[0, 1], [0, 1]], [[0, 1], [0, 1], [1, 0], [1, 0]],
        [[0, 0, 0, 1]]]) (z : V) : G.depth z ≠ 13 := by
  have hlen : T.length = 9 := by
    rcases hT with e | e <;>
      · have := congrArg List.length e
        simp only [List.length_drop, List.length_cons, List.length_nil] at this
        omega
  have hrow : ∀ i, i < 4 → (T.drop 5).getD i [] =
      (lv (5 + i + 1)).map (levelRow G (lv (5 + i))) := fun i hi => by
    rw [← hrows (5 + i) (by omega), List.getD_eq_getElem _ _ (by rw [List.length_drop]; omega),
      List.getD_eq_getElem _ _ (by omega), List.getElem_drop]
  refine Subf.depth_ne_thirteen_of_weedTenThree g hd h5 h21 hp hp1 hroot hdrop hc (lv := lv)
    (fun i hi => hlv i (by omega)) ?_ ?_ ?_ ?_ z
  · exact (hrow 0 (by omega)).symm.trans (by rcases hT with e | e <;> simp [e])
  · exact (hrow 1 (by omega)).symm.trans (by rcases hT with e | e <;> simp [e])
  · exact (hrow 2 (by omega)).symm.trans (by rcases hT with e | e <;> simp [e])
  · exact hT.imp (fun e => (hrow 3 (by omega)).symm.trans (by simp [e]))
      fun e => (hrow 3 (by omega)).symm.trans (by simp [e])

/-- **W10.3 and W10.4 behind five chain edges are settled.** -/
theorem settles_weedTenThreeStates : ∀ s ∈ weedTenThreeStates, Settles.{u} 5 s := by
  intro s hs
  refine settles_of_false fun 𝔄 _ _ _ _ L hst hR h5 h21 m c c' lv lv' hm _ hc hc' hn h => ?_
  have hspec := List.all_eq_true.1 weedTenThreeStates_spec s hs
  simp only [Bool.and_eq_true, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    decide_eq_true_eq, List.contains_eq_mem] at hspec
  obtain ⟨⟨hdead, hstep⟩, hrows⟩ := hspec
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  swap
  · refine Subf.false_of_weedTenThreeDead hst h5 hc hc' h ?_
    simp only [Subf.weedTenThreeDead, Bool.and_eq_true, Nat.ble_eq] at hdead ⊢
    exact ⟨by obtain ⟨k, rfl⟩ := hm; omega, hdead.2⟩
  have hd : 2 < L.modulus := by nlinarith [L.modulus_pos]
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus :=
    L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  obtain ⟨-, hlen, hl, hl'⟩ := isStableDepth_of_mem_stableSteps h hstep
  obtain ⟨p, hp, hp1, hroot, hall, -, -⟩ :=
    popa_stability hst hd (n := 6) (k := 8) (by omega) (by omega) ⟨c, hc⟩ hn hl hl'
  -- one of the graphs has no vertex at depth thirteen
  have hthirteen : (∀ z, L.wgraph.depth z ≠ 13) ∨ ∀ z, L.dual.wgraph.depth z ≠ 13 := by
    have hget : ∀ (f : LevelUnits → List (List ℕ)) {i : ℕ} (hi : i < s.length),
        (s.map f).getD i [] = f s[i] := fun f i hi => by
      rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]
    refine hrows.imp (fun e => ?_) fun e => ?_
    · refine depth_ne_thirteen_of_rows hG L.modulus_pos h5 h21 hp hp1 hroot
        (fun k hk => (hall k hk).2.1) hc (lv := lv) (fun i hi => ?_) (fun i hi => ?_) e <;>
        rw [List.length_map] at hi
      · simpa using h.isLevelList_left i hi
      · exact (hget _ hi).trans (h.describes i hi).rows_eq.1
    · refine depth_ne_thirteen_of_rows hG' L.modulus_pos h5 h21 hp hp1 hroot
        (fun k hk => (hall k hk).2.2.2) hc' (lv := lv') (fun i hi => ?_) (fun i hi => ?_) e <;>
        rw [List.length_map] at hi
      · simpa using h.isLevelList_right i hi
      · exact (hget _ hi).trans (h.describes i hi).rows_eq.2
  have hk : L.modulus ^ 2 < ((5 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hF := soundFrom_searchFilters hst (p := 5251) (q := 1000) (by push_cast; linarith) 0
  obtain ⟨kv, kv', t, ht, hleaf⟩ := exists_leaf_of_closesWith hG hG' hk hk hF weedTenThree_closes
    (List.mem_flatMap.2 ⟨s, hs, List.mem_map.2 ⟨[], by simp, List.append_nil s⟩⟩) h
  have hc₁ := hc.mono (show 1 ≤ 0 + 5 + 1 by omega)
  have hc₁' := hc'.mono (show 1 ≤ 0 + 5 + 1 by omega)
  simp only [weedTenThreeLeaf, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
    at hleaf
  rcases hleaf with ((hleaf | hleaf) | hleaf) | hleaf
  · exact false_of_stableBreakDead hst hd (by omega) hc hn ht hleaf
  · simp only [reachesThirteen, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
      at hleaf
    have h12 : 12 < t.length := by
      by_contra hh
      rw [List.getD_eq_default _ _ (not_lt.1 hh)] at hleaf
      exact hleaf.1 rfl
    obtain ⟨hl₁, hl₂⟩ := (ht.describes 12 h12).rows_eq
    rw [List.getD_eq_getElem _ _ h12, hl₁, hl₂] at hleaf
    rcases hthirteen with h13 | h13
    · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (kv 13) fun e => hleaf.1 (by rw [e, List.map_nil])
      exact h13 z (((ht.isLevelList_left 13 h12).2 z).1 hz)
    · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (kv' 13) fun e => hleaf.2 (by
        rw [e, List.map_nil])
      exact h13 z (((ht.isLevelList_right 13 h12).2 z).1 hz)
  · obtain ⟨i, hi, hrow⟩ := List.mem_iff_getElem.1 hleaf
    have hlen := congrArg List.length weedTenThreeShortRows_killed
    rw [List.length_zipWith, List.length_replicate] at hlen
    have hkill := List.getElem_of_eq weedTenThreeShortRows_killed
      (i := i) (by rw [List.length_zipWith]; omega)
    rw [List.getElem_zipWith, List.getElem_replicate, hrow] at hkill
    exact false_of_finishedProductKill hst ht hc₁ hc₁' (by simpa [chainState] using hkill)
  · exact false_of_weedTenThreeClosed hst hR ht hc₁ hc₁' hleaf

end FarTopology.Subfactor
