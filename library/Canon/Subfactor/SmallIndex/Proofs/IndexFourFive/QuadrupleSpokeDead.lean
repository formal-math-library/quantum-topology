import Canon.Lemmas.SmallIndexSubfactors.Completeness.QuadrupleSpokeState
import Canon.Subfactor.SmallIndex.Proofs.IndexFourFive.QuadrupleSpokes

/-!
# The states of the weeds Q and Q prime below index five are dead

A realised lattice has no truncation that passes `SmallIndexSubfactors.spokeQDead`: the branch is
at depth four and the arm ends at depth six, so only the truncations of `3311` remain.

## Main results

* `SmallIndexSubfactors.false_of_spokeQDead`: no truncation of a realised lattice passes the
  test.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration

universe u

namespace SmallIndexSubfactors

open Subfactor

/-- **Soundness of `spokeQDead`** at every translate and every modulus above `2`. -/
theorem false_of_spokeQDead {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    {L : LambdaLattice 𝔄} (hst : L.IsStandard) (hL : IsRealised.{u} L) (hd : 2 < L.modulus)
    {D : DepthMatching L.wgraph L.dual.wgraph} {m r : ℕ} (hr : 2 ≤ r)
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom D m lv lv' s) (hdead : spokeQDead r s = true) :
    False := by
  simp only [spokeQDead, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Nat.ble_eq,
    List.isEmpty_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hdead
  obtain ⟨hpoint, hcase⟩ := hdead
  obtain ⟨P, B, C, P', B', C', hq⟩ :=
    exists_quadrupleSpoke_of_spokeQPoint (by omega) hc hc' h hpoint
  obtain ⟨h4, -⟩ := eq_four_of_quadruple_spoke hst hL hd hq
  have hm := Nat.even_iff.1 h.even
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ r = 3 := by omega
  have g := L.isGraded_wgraph hst
  obtain ⟨hP, -⟩ := weights_of_quadruple_spoke hst hq
  obtain ⟨hall, -⟩ := stable_of_quadruple_spoke hst hd hq
  have hPadj := hq.adj P ((hq.level P).2 (.inl rfl))
  have hB := fun y hy => (hq.univalent y hy).1
  have hC := fun y hy => (hq.univalent y hy).2
  obtain ⟨x, hxd, -⟩ :=
    exists_spoke_vertex g hd.le hq.two_le hq.chain hall hq.level hPadj hB hC hP 2 (by norm_num)
  have hlt :=
    depth_lt_of_spoke g hd.le hq.two_le hq.chain hall hq.level hPadj hB hC hP
  rcases hcase with (hcase | ⟨hlen, hnil⟩) | ⟨hlen, hne⟩
  · exact hcase rfl
  · have hrows := (h.describes 5 (by omega)).rows_eq.1
    rw [List.getD_eq_getElem _ _ (by omega : 5 < s.length), hrows, List.map_eq_nil_iff] at hnil
    have hx := ((h.isLevelList_left 6 (by omega)).2 x).2 (by rw [hxd])
    simp [hnil] at hx
  · have hrows := (h.describes 6 (by omega)).rows_eq.1
    rw [List.getD_eq_getElem _ _ (by omega : 6 < s.length), hrows, ne_eq,
      List.map_eq_nil_iff] at hne
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    have := ((h.isLevelList_left 7 (by omega)).2 y).1 hy
    have := hlt y
    omega

end SmallIndexSubfactors
