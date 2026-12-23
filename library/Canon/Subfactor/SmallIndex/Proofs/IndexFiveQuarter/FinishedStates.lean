import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Five
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Four
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Three
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Two
import Canon.Lemmas.TopologicalTheories.Subfactor.Vines.Finished
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FinishedKillsTwo
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FinishedKillsThree1
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FinishedKillsThree2
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FinishedKillsThree3

/-!
# Index up to `21 / 4`: the finished states of the search

Every finished state of the search is impossible at every length of its chain, except two kinds
of listed states: the survivors behind two or three chain edges, which are the graphs of the
models and three others, and the open states behind four or more, whose families have an equation
of degree above seven or two moduli above two.

## Main definitions

* `FarTopology.Subfactor.finishedSurvivors{Two,Three}`: the survivors, with the lengths
  of their chains.
* `FarTopology.Subfactor.finishedOpen{Four,Five}`: the open states.

## Main results

* `FarTopology.Subfactor.mem_of_fiveQuarterFinishedTwo`
* `FarTopology.Subfactor.mem_of_fiveQuarterFinishedThree`
* `FarTopology.Subfactor.mem_of_fiveQuarterFinishedFour`
* `FarTopology.Subfactor.mem_of_fiveQuarterFinishedFive`
-/

open SmallIndexSubfactors SmallIndexSubfactors.Enumeration Subfactor.Gap

universe u

namespace FarTopology.Subfactor

/-- The certificates behind three chain edges. -/
def finishedKillsThree : List (List ℕ × ℕ × FinishedKill) :=
  finishedKillsThreePart1 ++ finishedKillsThreePart2 ++ finishedKillsThreePart3

/-- The survivors behind two chain edges, with their lengths of the chain. -/
def finishedSurvivorsTwo : List (ℕ × List LevelUnits) :=
  [(2, 3), (2, 12), (2, 25), (2, 26), (2, 27), (2, 28), (2, 29)].map fun p =>
    (p.1, Subf.fiveQuarterFinishedTwo.getD p.2 [])

/-- The survivors behind three chain edges, with their lengths of the chain. -/
def finishedSurvivorsThree : List (ℕ × List LevelUnits) :=
  [(3, 30), (3, 34), (3, 38)].map fun p =>
    (p.1, Subf.fiveQuarterFinishedThree.getD p.2 [])

/-- The open states behind four or more chain edges: their families have an equation of degree
above seven or two moduli above two. -/
def finishedOpenFour : List (List LevelUnits) :=
  [19].map
    (Subf.fiveQuarterFinishedFour.getD · [])

/-- The open states behind five or more chain edges: their families have an equation of degree
above seven or two moduli above two. -/
def finishedOpenFive : List (List LevelUnits) :=
  ([59, 78, 96, 97, 98, 100, 101, 102, 104, 105, 106, 107, 109, 110, 111, 113, 114, 115, 116,
    117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134]).map
    (Subf.fiveQuarterFinishedFive.getD · [])

/-- The position in `Subf.finishedQuarterOdd` of the family of each state behind five or more
chain edges, `0` for the states that need none; the kernel then checks one family for each. -/
def finishedFamilyFive : List ℕ :=
  [0, 0, 0, 1, 2, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10, 10, 10, 11, 12, 13, 14, 14, 15, 16, 16, 16,
   16, 17, 17, 18, 19, 3, 20, 21, 22, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 32, 33, 34,
   35, 36, 37, 38, 39, 40, 41, 42, 0, 43, 43, 43, 43, 44, 45, 46, 46, 47, 48, 49, 48, 50, 51, 52,
   53, 54, 55, 0, 54, 54, 54, 56, 57, 58, 58, 59, 60, 31, 31, 61, 62, 63, 64, 65, 66, 0, 0, 0,
   67, 0, 0, 0, 68, 0, 0, 0, 0, 69, 0, 0, 0, 70, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0]

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

variable {D : DepthMatching L.wgraph L.dual.wgraph} {c : ℕ → L.PrincipalVertex}
  {c' : ℕ → L.dual.PrincipalVertex} {lv : ℕ → List L.PrincipalVertex}
  {lv' : ℕ → List L.dual.PrincipalVertex} {t : List LevelUnits}

set_option maxHeartbeats 4000000 in -- the kernel checks the certificates of all states
/-- **The finished states behind two chain edges** are survivors. -/
theorem mem_of_fiveQuarterFinishedTwo (hst : L.IsStandard) (hR : IsRealised.{u} L)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 3 c)
    (hc' : L.dual.wgraph.IsChainOf 3 c') (ht : t ∈ Subf.fiveQuarterFinishedTwo)
    (hs : IsTruncationFrom D 0 lv lv' (chainState 2 ++ t)) : (2, t) ∈ finishedSurvivorsTwo := by
  have hall : (List.range Subf.fiveQuarterFinishedTwo.length).all (fun i =>
      settledAt finishedKillsTwo finishedSurvivorsTwo i
        (Subf.fiveQuarterFinishedTwo.getD i []) 2) = true := by decide +kernel
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
  have := List.all_eq_true.1 hall i (List.mem_range.2 hi)
  rw [List.getD_eq_getElem _ _ hi] at this
  simpa using mem_of_settledAt hst hR h5 h21 (m := 0) (r := 2) Even.zero
    (by simpa using hc) (by simpa using hc') hs (by simpa using this)

set_option maxHeartbeats 4000000 in -- the kernel checks the certificates of all states
/-- **The finished states behind three chain edges** are survivors. -/
theorem mem_of_fiveQuarterFinishedThree (hst : L.IsStandard) (hR : IsRealised.{u} L)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hc : L.wgraph.IsChainOf 4 c)
    (hc' : L.dual.wgraph.IsChainOf 4 c') (ht : t ∈ Subf.fiveQuarterFinishedThree)
    (hs : IsTruncationFrom D 0 lv lv' (chainState 3 ++ t)) : (3, t) ∈ finishedSurvivorsThree := by
  -- separate ranges keep the memory of the kernel bounded
  have hall : ∀ j ∈ List.range' 0 90 ++ List.range' 90 30 ++ List.range' 120 10 ++
      List.range' 130 10 ++ List.range' 140 6 ++ List.range' 146 4,
      settledAt finishedKillsThree finishedSurvivorsThree j
        (Subf.fiveQuarterFinishedThree.getD j []) 3 = true := by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨List.all_eq_true.1 (by decide +kernel), List.all_eq_true.1 (by decide +kernel)⟩,
      List.all_eq_true.1 (by decide +kernel)⟩, List.all_eq_true.1 (by decide +kernel)⟩,
      List.all_eq_true.1 (by decide +kernel)⟩, List.all_eq_true.1 (by decide +kernel)⟩
  have hlen : Subf.fiveQuarterFinishedThree.length = 150 := by decide +kernel
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
  have := hall i (by simp only [List.mem_append, List.mem_range'_1]; omega)
  rw [List.getD_eq_getElem _ _ hi] at this
  simpa using mem_of_settledAt hst hR h5 h21 (m := 0) (r := 3) Even.zero
    (by simpa using hc) (by simpa using hc') hs (by simpa using this)

set_option maxHeartbeats 4000000 in -- the kernel checks the certificates of all states
/-- **The finished states behind four or more chain edges** are open. -/
theorem mem_of_fiveQuarterFinishedFour (hst : L.IsStandard) (hR : IsRealised.{u} L)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) {m : ℕ} (hm : Even m)
    (hc : L.wgraph.IsChainOf (m + 4 + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + 4 + 1) c')
    (ht : t ∈ Subf.fiveQuarterFinishedFour) (hs : IsTruncationFrom D m lv lv' (chainState 4 ++ t)) :
    t ∈ finishedOpenFour := by
  have hall : (List.range Subf.fiveQuarterFinishedFour.length).all (fun i =>
      decide (Subf.fiveQuarterFinishedFour.getD i [] ∈ finishedOpenFour) ||
      settledAbove Subf.finishedQuarterEven finishedKillsFour [] 4 i
        (Subf.fiveQuarterFinishedFour.getD i [])) = true := by decide +kernel
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
  have := List.all_eq_true.1 hall i (List.mem_range.2 hi)
  rw [List.getD_eq_getElem _ _ hi] at this
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  refine this.resolve_right fun h => absurd (mem_of_settledAbove hst hR h5 h21 hm hc hc' hs
    (fun K hK => Subf.check_of_mem_finishedQuarter (List.mem_append_left _ hK)) h) List.not_mem_nil

set_option maxHeartbeats 4000000 in -- the kernel checks the certificates of all states
/-- **The finished states behind five or more chain edges** are open. -/
theorem mem_of_fiveQuarterFinishedFive (hst : L.IsStandard) (hR : IsRealised.{u} L)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) {m : ℕ} (hm : Even m)
    (hc : L.wgraph.IsChainOf (m + 5 + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + 5 + 1) c')
    (ht : t ∈ Subf.fiveQuarterFinishedFive) (hs : IsTruncationFrom D m lv lv' (chainState 5 ++ t)) :
    t ∈ finishedOpenFive := by
  -- separate ranges keep the memory of the kernel bounded
  have hall : ∀ j ∈ List.range' 0 50 ++ List.range' 50 30 ++ List.range' 80 20 ++
      List.range' 100 35, (decide (Subf.fiveQuarterFinishedFive.getD j [] ∈ finishedOpenFive) ||
      settledAbove ((Subf.finishedQuarterOdd.drop (finishedFamilyFive.getD j 0)).take 1)
        finishedKillsFive [] 5 j (Subf.fiveQuarterFinishedFive.getD j [])) = true := by
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨List.all_eq_true.1 (by decide +kernel), List.all_eq_true.1 (by decide +kernel)⟩,
      List.all_eq_true.1 (by decide +kernel)⟩, List.all_eq_true.1 (by decide +kernel)⟩
  have hlen : Subf.fiveQuarterFinishedFive.length = 135 := by decide +kernel
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
  have := hall i (by simp only [List.mem_append, List.mem_range'_1]; omega)
  rw [List.getD_eq_getElem _ _ hi] at this
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  refine this.resolve_right fun h => absurd (mem_of_settledAbove hst hR h5 h21 hm hc hc' hs
    (fun K hK => Subf.check_of_mem_finishedQuarter (List.mem_append_right _
      (List.mem_of_mem_drop (List.mem_of_mem_take hK)))) h) List.not_mem_nil

end FarTopology.Subfactor
