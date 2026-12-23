import Canon.Lemmas.TopologicalTheories.Subfactor.DepthTwo.Levels
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Five
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.FiveFromThree
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Four
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Leaves
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Pruned.ClosedFilters
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Three
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Two
import Canon.Lemmas.SmallIndexSubfactors.Completeness.CoverRuns
import Canon.Lemmas.SmallIndexSubfactors.NonChain

/-!
# Index up to `21 / 4`: the lattices with one vertex at depth two

A standard λ-lattice of squared modulus in `(5, 21 / 4]` with one vertex at depth two, not
Temperley–Lieb–Jones, branches at a depth `n ≥ 2`. The runs of the search from `2`, `3` and `4`
chain edges then leave a truncation recorded by one of the listed states: those from `2` edges at
offset `0`, those from `3` and `4` at every even offset. A state from `3` edges at a positive
offset gives one of those from `5` edges two depths lower.

## Main definitions

* `FarTopology.Subfactor.fiveQuarterResidual`: the listed states behind `r` chain edges.

## Main results

* `FarTopology.Subfactor.exists_residual_of_runs`: the cover.
-/

open Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace FarTopology.Subfactor

/-- The states at which the search from `r` chain edges stops, `2 ≤ r ≤ 5`. -/
def fiveQuarterResidual : ℕ → List (List LevelUnits)
  | 2 => Subf.fiveQuarterResidualTwo
  | 3 => Subf.fiveQuarterResidualThree
  | 4 => Subf.fiveQuarterResidualFour
  | 5 => Subf.fiveQuarterResidualFive
  | _ => []

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- With one vertex at depth `2` the principal graph is a chain up to depth `3`. -/
theorem isChain_three_of_card_level_two_eq_one (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4)
    (h1 : (L.wgraph.level 2).card = 1) : L.wgraph.IsChain 3 := by
  have h := L.isGraded_wgraph hst
  obtain ⟨c, hc⟩ := isChain_two_wgraph_of_alg_eq_bot hst h01
  obtain ⟨P, hP⟩ := Finset.card_eq_one.1 h1
  have honly : ∀ Q : L.PrincipalVertex, Q.1 = 2 → Q = P := fun Q hQ => by
    have hQ' : Q ∈ L.wgraph.level 2 := h.mem_level.2 hQ
    rwa [hP, Finset.mem_singleton] at hQ'
  have hP2 : P.1 = 2 := h.mem_level.1 (by rw [hP]; exact Finset.mem_singleton_self P)
  refine ⟨fun k => if k < 2 then c k else P, fun k hk => ?_, fun k hk => ?_⟩
  · by_cases hk2 : k < 2
    · simp only [if_pos hk2]
      exact hc.1 k hk2
    · obtain rfl : k = 2 := by omega
      simp only [if_neg hk2]
      exact ⟨hP2, honly⟩
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact hc.2 0 (by omega)
    · exact adj_level_two_eq_one hst h01 h5 h21 hc hP2

/-- **The cover.** When the tables of the search from `2`, `3` and `4` chain edges close, a lattice
with one vertex at depth `2` has a truncation recorded by a listed state. -/
theorem exists_residual_of_runs
    (hrun : ∀ r ∈ List.range' 2 3, ∃ T, closesWith 5 (Subf.closedFilters 5251 1000)
      (fun s => stillChain r (s.map LevelUnits.leftRows) ||
        Subf.listedLeaf r (fiveQuarterResidual r) s) (chainState r :: T) = true)
    (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4)
    (hT : ¬ L.toCommutingSquareLattice.IsTemperleyLiebJones)
    (h1 : (L.wgraph.level 2).card = 1) :
    ∃ m r c c' lv lv' s, Even m ∧ r ∈ List.range' 2 4 ∧ (m = 0 ∨ 4 ≤ r) ∧
      L.wgraph.IsChainOf (m + r + 1) c ∧ L.dual.wgraph.IsChainOf (m + r + 1) c' ∧
      ¬ L.wgraph.IsChain (m + r + 2) ∧ IsTruncationFrom (depthMatching L hst) m lv lv' s ∧
      s ∈ fiveQuarterResidual r := by
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus :=
    L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  obtain ⟨n, c, c', hc, hc', hn, -⟩ := exists_chain_stop_dual L hst hT
  have h2 : 2 ≤ n := Nat.le_of_not_lt fun hlt => hn <| by
    obtain ⟨e, he⟩ := isChain_three_of_card_level_two_eq_one hst h01 h5 h21 h1
    exact ⟨e, he.mono (by omega)⟩
  have hk : L.modulus ^ 2 < ((5 : ℕ) : ℝ) + 1 := by push_cast; linarith
  obtain ⟨m, r, lv, lv', s, rfl, hm, hr, hmr, hs, hl⟩ :=
    exists_leaf_of_tables hG hG' hk hk (depthMatching L hst)
      (fun m _ => Subf.soundFrom_closedFilters hst (by push_cast; linarith) m) hc hc' hn h2
      (by norm_num : 2 ≤ 3)
      (leaf := fun r s => Subf.listedLeaf r (fiveQuarterResidual r) s) hrun
  obtain ⟨t, ht, kv, kv', hkv⟩ := Subf.exists_mem_of_listedLeaf hst h5.le hc hc' hn hs hl
  have hr5 : r ≤ 5 := by
    by_contra hlt
    match r, ht with
    | _ + 6, ht => simp [fiveQuarterResidual] at ht
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => omega
  by_cases hm4 : m = 0 ∨ 4 ≤ r
  · exact ⟨m, r, c, c', kv, kv', t, hm, List.mem_range'_1.2 ⟨hr, by omega⟩, hm4, hc, hc', hn,
      hkv, ht⟩
  · obtain rfl : r = 3 := by omega
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by obtain ⟨i, rfl⟩ := hm; omega⟩
    have hj : Even j := (Nat.even_add.1 hm).2 even_two
    have he : j + 2 + 3 = j + 5 := by omega
    rw [he] at hc hc' hn
    obtain ⟨t', ht', jv, jv', hjv⟩ :=
      Subf.exists_mem_residualFive_of_three hst h21 hj hc hc' ht hkv
    exact ⟨j, 5, c, c', jv, jv', t', hj, List.mem_range'_1.2 ⟨by omega, by omega⟩,
      Or.inr (by omega), hc, hc', hn, hjv, ht'⟩

end FarTopology.Subfactor
