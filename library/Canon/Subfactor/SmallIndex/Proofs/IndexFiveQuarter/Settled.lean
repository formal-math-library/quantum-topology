import Canon.Lemmas.TopologicalTheories.Subfactor.LoneNeighbour.LongTail
import Canon.Lemmas.TopologicalTheories.Subfactor.LoneNeighbour.TailTwo
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.CyclicSpokeLeaf
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.FourFourFourTwoLeaf
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.SuLeaves
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.ThreeSpokeLeaf
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.TwoDTwoLeaf
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedElevenFive
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedElevenFour
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedElevenOne
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedElevenSix
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedElevenThree
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedElevenTwo
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedFFourDead
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedTenOneDead
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedTenEight
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedTenNine
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.WeedTenSix
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedBDead
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedCDead
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.Completeness
import Canon.Subfactor.SmallIndex.Proofs.TenOfParts

/-!
# Index up to `21 / 4`: the states that are settled

A state behind `r` chain edges is settled when every realised lattice of squared modulus in
`(5, 21 / 4]` with a truncation recorded by it has one at offset `0` with one of seven shapes:
those of `su(3)` at level four, of the `2D2` pair, of the spokes `3333` and of `4442`. When all
the states at which the search stops are settled, the lattices with one vertex at depth two have
these shapes.

## Main definitions

* `FarTopology.Subfactor.fiveQuarterShape`: the seven shapes.
* `FarTopology.Subfactor.Settles`: the settled states.
* `FarTopology.Subfactor.weedKilled`: the tests for impossible weeds and tails.

## Main results

* `FarTopology.Subfactor.settles_of_weedKilled`: what these tests accept is settled.
* `FarTopology.Subfactor.exists_shape_of_settles`: the shapes from settled states.
-/

open Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

universe u

namespace FarTopology.Subfactor

/-- The seven shapes of a lattice with one vertex at depth two. -/
noncomputable def fiveQuarterShape (s : List LevelUnits) : Bool :=
  suThreeFourLeaf s || twoDTwoLeaf s || twoDTwoDualLeaf s || q3333Leaf s || cyclicSpokeLeaf s ||
    cyclicSpokeDualLeaf s || q4442Leaf s

/-- A realised lattice of the range with a truncation recorded by `s` behind `r` chain edges has
one of the seven shapes. -/
def Settles (r : ℕ) (s : List LevelUnits) : Prop :=
  ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)
    (hst : L.IsStandard), IsRealised.{u} L → L.alg 0 1 = ⊥ → 5 < L.modulus ^ 2 →
    L.modulus ^ 2 ≤ 21 / 4 → ∀ (m : ℕ) (c : ℕ → L.PrincipalVertex)
      (c' : ℕ → L.dual.PrincipalVertex) (lv : ℕ → List L.PrincipalVertex)
      (lv' : ℕ → List L.dual.PrincipalVertex), Even m → (m = 0 ∨ 4 ≤ r) →
      L.wgraph.IsChainOf (m + r + 1) c → L.dual.wgraph.IsChainOf (m + r + 1) c' →
      ¬ L.wgraph.IsChain (m + r + 2) → IsTruncationFrom (depthMatching L hst) m lv lv' s →
      ∃ kv kv' t, IsTruncationFrom (depthMatching L hst) 0 kv kv' t ∧ fiveQuarterShape t = true

/-- A state with one of the shapes behind fewer than four chain edges is settled. -/
theorem settles_of_shape {r : ℕ} (hr : r < 4) {s : List LevelUnits}
    (hs : fiveQuarterShape s = true) : Settles.{u} r s := by
  intro _ _ _ _ _ _ _ _ _ _ _ m _ _ lv lv' _ hmr _ _ _ h
  obtain rfl : m = 0 := hmr.resolve_right (by omega)
  exact ⟨lv, lv', s, h, hs⟩

/-- A state at which every lattice of the range is impossible is settled. -/
theorem settles_of_false {r : ℕ} {s : List LevelUnits}
    (h : ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)
      (hst : L.IsStandard), IsRealised.{u} L → 5 < L.modulus ^ 2 → L.modulus ^ 2 ≤ 21 / 4 →
      ∀ (m : ℕ) (c : ℕ → L.PrincipalVertex) (c' : ℕ → L.dual.PrincipalVertex)
        (lv : ℕ → List L.PrincipalVertex) (lv' : ℕ → List L.dual.PrincipalVertex), Even m →
        (m = 0 ∨ 4 ≤ r) → L.wgraph.IsChainOf (m + r + 1) c →
        L.dual.wgraph.IsChainOf (m + r + 1) c' → ¬ L.wgraph.IsChain (m + r + 2) →
        IsTruncationFrom (depthMatching L hst) m lv lv' s → False) : Settles.{u} r s :=
  fun 𝔄 _ _ _ _ L hst hR _ h5 h21 m c c' lv lv' hm hmr hc hc' hn hs =>
    (h 𝔄 L hst hR h5 h21 m c c' lv lv' hm hmr hc hc' hn hs).elim

/-- The tests for impossible weeds and long tails at every squared modulus in `(5, 21 / 4]`. -/
noncomputable def weedKilled (r : ℕ) (s : List LevelUnits) : Bool :=
  Subf.weedElevenOneDead r s || Subf.weedElevenTwoDead r s || Subf.weedElevenThreeDead r s ||
    Subf.weedElevenFourDead r s || Subf.weedElevenFiveDead r s || Subf.weedElevenSixDead r s ||
    Subf.weedTenOneDead r s || Subf.weedTenSixDead r s || weedBDead r s || weedCDead r s ||
    weedFDead r s || Subf.weedTenNineDead r s || Subf.weedTenEightDead r s ||
    Subf.longTailDead r s

/-- **What these tests accept is settled.** -/
theorem settles_of_weedKilled {r : ℕ} {s : List LevelUnits} (hs : weedKilled r s = true) :
    Settles.{u} r s := by
  refine settles_of_false fun _ _ _ _ _ L hst _ h5 h21 m c c' lv lv' _ _ hc hc' hn h => ?_
  have h4 : 4 < L.modulus ^ 2 := by linarith
  simp only [weedKilled, Bool.or_eq_true] at hs
  rcases hs with
    ((((((((((((h' | h') | h') | h') | h') | h') | h') | h') | h') | h') | h') | h') | h') | h'
  · exact Subf.false_of_weedElevenOneDead hst h5 h21 hc hc' h h'
  · exact Subf.false_of_weedElevenTwoDead hst h5 h21 hc hc' h h'
  · exact Subf.false_of_weedElevenThreeDead hst h5 h21 hc hc' h h'
  · exact Subf.false_of_weedElevenFourDead hst h5 h21 hc hc' h h'
  · exact Subf.false_of_weedElevenFiveDead hst h5 h21 hc hc' h h'
  · exact Subf.false_of_weedElevenSixDead hst h5 h21 hc hc' h h'
  · exact Subf.false_of_weedTenOneDead hst h5 hc hc' h h'
  · exact Subf.false_of_weedTenSixDead hst hc hc' h h'
  · exact false_of_weedBDead hst (by nlinarith [L.modulus_pos]) hc hc' hn h h'
  · exact false_of_weedCDead hst h4 h21 hc hc' h h'
  · exact Subf.false_of_weedFDead_of_five_lt hst h5 h21 hc hc' h h'
  · exact Subf.false_of_weedTenNineDead hst h5 h21 hc hc' h h'
  · exact Subf.false_of_weedTenEightDead hst h5 h21 hc hc' h h'
  · exact Subf.false_of_longTailDead hst h5 h21 hc hc' h h'

/-- The long tails behind two chain edges are settled. -/
theorem settles_tailsTwo : ∀ s ∈ Subf.fiveQuarterTailsTwo.map fun t => chainState 2 ++ t,
    Settles.{u} 2 s := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  exact settles_of_false fun _ _ _ _ _ L hst _ h5 _ m _ _ _ _ _ _ hc hc' _ h =>
    Subf.false_of_mem_fiveQuarterTailsTwo hst (by linarith) hc hc' ht h

/-- The long tails behind three chain edges are settled. -/
theorem settles_tailsThree : ∀ s ∈ Subf.fiveQuarterTailsThree.map fun t => chainState 3 ++ t,
    Settles.{u} 3 s := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  exact settles_of_false fun _ _ _ _ _ L hst _ h5 h21 m _ _ _ _ _ _ hc hc' _ h =>
    Subf.false_of_mem_fiveQuarterTailsThree hst h5 h21 hc hc' ht h

/-- The long tails behind five chain edges are settled. -/
theorem settles_tailsFive : ∀ s ∈ Subf.fiveQuarterTailsFive.map fun t => chainState 5 ++ t,
    Settles.{u} 5 s := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  exact settles_of_false fun _ _ _ _ _ L hst _ h5 h21 m _ _ _ _ _ _ hc hc' _ h =>
    Subf.false_of_mem_fiveQuarterTailsFive hst h5 h21 hc hc' ht h

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **The shapes.** When the runs of the search close and the states at which they stop are
settled, a realised lattice of the range with one vertex at depth `2`, not Temperley–Lieb–Jones,
has one of the seven shapes. -/
theorem exists_shape_of_settles
    (hrun : ∀ r ∈ List.range' 2 3, ∃ T, closesWith 5 (Subf.closedFilters 5251 1000)
      (fun s => stillChain r (s.map LevelUnits.leftRows) ||
        Subf.listedLeaf r (fiveQuarterResidual r) s) (chainState r :: T) = true)
    (hsettle : ∀ r ∈ List.range' 2 4, ∀ s ∈ fiveQuarterResidual r, Settles.{u} r s)
    (hst : L.IsStandard) (hR : IsRealised.{u} L) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4)
    (hT : ¬ L.toCommutingSquareLattice.IsTemperleyLiebJones)
    (h1 : (L.wgraph.level 2).card = 1) :
    ∃ lv lv' s, IsTruncationFrom (depthMatching L hst) 0 lv lv' s ∧ fiveQuarterShape s = true := by
  obtain ⟨m, r, c, c', lv, lv', s, hm, hr, hmr, hc, hc', hn, hs, hmem⟩ :=
    exists_residual_of_runs hrun hst h01 h5 h21 hT h1
  exact hsettle r hr s hmem 𝔄 L hst hR h01 h5 h21 m c c' lv lv' hm hmr hc hc' hn hs

end FarTopology.Subfactor
