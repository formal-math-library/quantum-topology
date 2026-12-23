import Canon.Lemmas.SmallIndexSubfactors.Completeness.BranchedArmDead
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ChainEndDead
import Canon.Lemmas.SmallIndexSubfactors.Completeness.CrossDead
import Canon.Lemmas.SmallIndexSubfactors.Completeness.StableDead
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedBDead
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedCDead
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedFDead
import Canon.Subfactor.SmallIndex.Proofs.IndexFourFive.QuadrupleSpokeDead
import Canon.Subfactor.SmallIndex.Proofs.IndexFourFive.Search
import Canon.Subfactor.SmallIndex.Proofs.IndexFourFive.SpokeOneDead
import Canon.Subfactor.SmallIndex.Proofs.NumberTheory.FinishedTable

/-!
# Index between four and five: the leaves of the search

The obstructions at squared modulus in `(4, 5)` in one test, the leaf test of the runs made from
it, the finished states and the eight shapes, and its soundness in the form that the search needs:
each leaf leads to a truncation at offset `0` with one of the eight shapes.

## Main definitions

* `SmallIndexSubfactors.fourFiveDead`: the impossible states.
* `SmallIndexSubfactors.fourFiveLeaf`: the leaves.

## Main results

* `SmallIndexSubfactors.false_of_fourFiveDead`: it fires on impossible states only.
* `SmallIndexSubfactors.exists_shape_of_fourFiveLeaf`: the leaves lead to the eight shapes.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration

universe u

namespace SmallIndexSubfactors

/-- The impossible states: the crossed triple point, broken stability, the branched arm, the weeds,
the spokes, and the chains that end. -/
noncomputable def fourFiveDead (r : ℕ) (s : List LevelUnits) : Bool :=
  crossDead r s || stableBreakDead r s || branchedArmDead r s || weedBDead r s ||
    weedCDead r s || weedFDead r s || spokeQDead r s || spokeOneDead r s ||
    chainEndDead r s

/-- The leaves of the runs: the impossible states, the finished states with all translates
settled, and the eight shapes themselves, below `R` chain edges or at a stable quadruple point
with two univalent branches. Of the finished states only those of the same sizes are tried. -/
noncomputable def fourFiveLeaf (R r : ℕ) (s : List LevelUnits) : Bool :=
  fourFiveDead r s ||
    finishedLeaf shapeLeaf (finishedEntries.filter fun e => sameSizes (s.drop r) e.tail) R r s ||
    ((decide (r < R) || spokeQPoint r s) && shapeLeaf s)

/-- **Soundness.** The test fires on no truncation of a realised standard λ-lattice of squared
modulus in `(4, 5)`, at offset `0` or from `R ≥ 3` chain edges at any even offset. -/
theorem false_of_fourFiveDead {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) (hst : L.IsStandard) (hL : IsRealised.{u} L)
    (h4 : 4 < L.modulus ^ 2) (h5 : L.modulus ^ 2 < 5) {R : ℕ} (hR : 3 ≤ R)
    {m r : ℕ} {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (hr : 2 ≤ r) (hmr : m = 0 ∨ R ≤ r)
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    (hn : ¬ L.wgraph.IsChain (m + r + 2))
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : fourFiveDead r s = true) : False := by
  have hd : 2 < L.modulus := by nlinarith [L.modulus_pos]
  simp only [fourFiveDead, Bool.or_eq_true] at hdead
  rcases hdead with ((((((((hs | hs) | hs) | hs) | hs) | hs) | hs) | hs) | hs)
  · exact false_of_crossDead hst hd hc hc' h hs
  · exact false_of_stableBreakDead hst hd (by omega) hc hn h hs
  · exact false_of_branchedArmDead hst h4 h5 (hmr.imp_right fun hle => hR.trans hle) hc h hs
  · exact false_of_weedBDead hst hd hc hc' hn h hs
  · exact false_of_weedCDead hst h4 (by linarith) hc hc' h hs
  · exact false_of_weedFDead hst h4 (Or.inl h5) hc hc' h hs
  · exact false_of_spokeQDead hst hL hd hr hc hc' h hs
  · exact false_of_spokeOneDead hst hL h4 h5 hc h hs
  · exact false_of_chainEndDead (L.isGraded_wgraph hst) hd.le hc h hs

/-- **Soundness of the leaves.** A realised standard λ-lattice of squared modulus in `(4, 5)` with
such a truncation has one at offset `0` with one of the eight shapes. -/
theorem exists_shape_of_fourFiveLeaf {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄) (hst : L.IsStandard) (hL : IsRealised.{u} L)
    (h4 : 4 < L.modulus ^ 2) (h5 : L.modulus ^ 2 < 5) {R : ℕ} (hR : 3 ≤ R)
    {m r : ℕ} {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (hm : Even m) (hr : 2 ≤ r) (hmr : m = 0 ∨ R ≤ r)
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    (hn : ¬ L.wgraph.IsChain (m + r + 2))
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hleaf : fourFiveLeaf R r s = true) :
    ∃ kv kv' t, IsTruncationFrom (depthMatching L hst) 0 kv kv' t ∧ shapeLeaf t = true := by
  simp only [fourFiveLeaf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hleaf
  rcases hleaf with (hs | hs) | ⟨hwhere, hs⟩
  · exact (false_of_fourFiveDead L hst hL h4 h5 hR hr hmr hc hc' hn h hs).elim
  · exact exists_of_finishedLeaf hst hL h4 h5
      (fun e he => check_of_mem_finishedEntries (List.mem_of_mem_filter he)) hm hmr hc hc' h hs
  · obtain rfl : m = 0 := by
      rcases hwhere with hlt | hpoint
      · exact hmr.resolve_right (Nat.not_le.2 hlt)
      · obtain ⟨P, B, C, P', B', C', hq⟩ :=
          exists_quadrupleSpoke_of_spokeQPoint (by omega) hc hc' h hpoint
        obtain ⟨h4', -⟩ := eq_four_of_quadruple_spoke hst hL (by nlinarith [L.modulus_pos]) hq
        have := Nat.even_iff.1 hm
        omega
    exact ⟨lv, lv', s, h, hs⟩

end SmallIndexSubfactors
