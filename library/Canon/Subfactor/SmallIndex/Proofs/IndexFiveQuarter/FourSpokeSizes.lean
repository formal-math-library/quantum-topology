import Canon.Lemmas.TopologicalTheories.Subfactor.FourSpokes.LevelSizes
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.Settled
import Canon.Subfactor.SmallIndex.Proofs.NumberTheory.FinishedKill

/-!
# Index up to `21 / 4`: four spokes with known sizes of the depths

The six states of the search that have a stable quadruple point without a univalent branch have,
for the arms that the square at the branch point leaves, one closing above each: the shapes
`3333` and `4442`, and `4442` seen from its short arm, where the weight next to the end of a long
arm is not an algebraic integer.

## Main definitions

* `FarTopology.Subfactor.spokeStates`: the six states, with their lengths of the chain.
* `FarTopology.Subfactor.spokeSizes`: the sizes of the depths above each chain.
* `FarTopology.Subfactor.shortArmKill`: the certificate for the graph from the short arm.

## Main results

* `FarTopology.Subfactor.exists_shape_of_spokeSizes`: a lattice with these sizes has a shape.
-/

open Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration

universe u

namespace FarTopology.Subfactor

/-- The states with a stable quadruple point and no univalent branch, with their lengths of the
chain at which the sides of the square can close. -/
def spokeStates : List (ℕ × List LevelUnits) :=
  [(2, Subf.fiveQuarterWeedsTwo.getD 2 []), (2, Subf.fiveQuarterWeedsTwo.getD 4 []),
    (3, Subf.fiveQuarterWeedsThree.getD 25 []), (3, Subf.fiveQuarterWeedsThree.getD 26 []),
    (4, Subf.fiveQuarterWeedsFour.getD 2 []), (4, Subf.fiveQuarterWeedsFour.getD 4 [])]

/-- The sizes of the depths from `1` on of `4442` from its short arm, of `3333` and of `4442`
from a long arm, by the length of the chain. -/
def spokeSizes : ℕ → List ℕ
  | 2 => [1, 1, 3, 3, 3, 3, 0]
  | 3 => [1, 1, 1, 3, 3, 3, 0]
  | _ => [1, 1, 1, 1, 3, 3, 2, 2, 0]

/-- The certificate that `4442` is no principal graph from the end of its short arm: the square
of the weight next to the end of a long arm is a root of `81 x ^ 2 - 54 x + 4`. -/
def shortArmKill : FinishedCertificate where
  base := 0
  y := [[-1, 0, 10, 0, -7, 0, 1], [0, 7, 0, -6, 0, 1], [1, 0, -3, 0, 1],
    [0, -2, 0, 1], [0, -2, 0, 1], [0, -2, 0, 1], [-1, 0, 1], [-1, 0, 1], [-1, 0, 1],
    [0, 1], [0, 1], [0, 1], [1], [1], [1]]
  e := 1
  cofactor := [-2, 1]
  f := [4, -6, 1]
  D := 9
  g := [0, 1]
  q := [0, 0, 2, 0, 8, 0, -17, 0, 8, 0, -1]
  u := [1]
  v := [1, 0, -1]
  r := 3
  p := 7
  h := [4, -54, 81]
  hq := [81]
  integrality := true
  index := 9

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

set_option maxHeartbeats 1000000 in -- the kernel runs three steps of the search for each state
/-- Three steps above each of the six states end in a shape or in the certificate. -/
private theorem descendants_closed : spokeStates.all (fun p =>
    (Subf.descendants 5 ((searchFilters 5251 1000).inter
        (Subf.levelSizeFilters (spokeSizes p.1))) 3 (chainState p.1 ++ p.2)).all fun s =>
      fiveQuarterShape s || intervalKill 5 6 (s.map LevelUnits.leftRows) shortArmKill) = true := by
  decide +kernel

/-- **The four spokes.** A realised lattice of the range with a truncation at one of the six
states whose depths have the sizes of the closed spokes has one of the seven shapes. -/
theorem exists_shape_of_spokeSizes (hst : L.IsStandard) (hR : IsRealised.{u} L)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) {r : ℕ} {t : List LevelUnits}
    (ht : (r, t) ∈ spokeStates) {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf 1 c) (hc' : L.dual.wgraph.IsChainOf 1 c')
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' (chainState r ++ t))
    (hsize : ∀ i < (spokeSizes r).length, (L.wgraph.level (i + 1)).card = (spokeSizes r).getD i 0 ∧
      (L.dual.wgraph.level (i + 1)).card = (spokeSizes r).getD i 0) :
    ∃ kv kv' s, IsTruncationFrom (depthMatching L hst) 0 kv kv' s ∧ fiveQuarterShape s = true := by
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus :=
    L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  have hk : L.modulus ^ 2 < ((5 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hF := (soundFrom_searchFilters hst (p := 5251) (q := 1000) (by push_cast; linarith) 0).inter
    (Subf.soundFrom_levelSizeFilters hG hG' (depthMatching L hst) (m := 0) (b := spokeSizes r)
      (by simpa only [Nat.zero_add] using hsize))
  obtain ⟨s, hs, kv, kv', hkv⟩ := Subf.exists_descendant hG hG' hk hk hF 3 h
  have := List.all_eq_true.1 (List.all_eq_true.1 descendants_closed _ ht) s hs
  rcases Bool.or_eq_true_iff.1 this with hshape | hkill
  · exact ⟨kv, kv', s, hkv, hshape⟩
  · exact (false_of_intervalKill hst hR (a := 5) (b := 6) (by exact_mod_cast h5)
      (by norm_num; linarith) hkv hc hc' hkill).elim

end FarTopology.Subfactor
