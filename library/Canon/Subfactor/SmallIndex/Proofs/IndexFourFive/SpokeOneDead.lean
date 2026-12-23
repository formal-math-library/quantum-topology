import Canon.Lemmas.SmallIndexSubfactors.Completeness.SpokeOneDead
import Canon.Subfactor.SmallIndex.Proofs.IndexFourFive.OneLeafSpoke

/-!
# States with one univalent branch at a stable quadruple point are no leaves below five

Below five a realised lattice with such a point has it at depth three and stops one depth above
it, as for `2221`, so every state that passes `SmallIndexSubfactors.spokeOneDead` is
impossible at every translate.

## Main results

* `SmallIndexSubfactors.false_of_spokeOneDead`: soundness of the test.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

universe u

namespace SmallIndexSubfactors

open Subfactor

/-- **Soundness of the test.** -/
theorem false_of_spokeOneDead {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    {L : LambdaLattice 𝔄} (hst : L.IsStandard) (hreal : IsRealised.{u} L)
    (h4 : 4 < L.modulus ^ 2) (h5 : L.modulus ^ 2 < 5)
    {D : DepthMatching L.wgraph L.dual.wgraph} {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom D m lv lv' s) (hdead : spokeOneDead r s = true) : False := by
  simp only [spokeOneDead, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, bne_iff_ne] at hdead
  obtain ⟨⟨⟨⟨hr, hlen⟩, hl⟩, hrt⟩, hshape⟩ := hdead
  obtain ⟨h0, h0'⟩ := (h.describes r (by omega)).rows_eq
  obtain ⟨h1, h1'⟩ := (h.describes (r + 1) (by omega)).rows_eq
  rw [List.getD_eq_getElem _ _ (show r < s.length by omega),
    List.getD_eq_getElem _ _ (show r + 1 < s.length by omega)] at hl hrt
  rw [h0, h1, levelList_eq_chain hc (Nat.lt_succ_self _) (h.isLevelList_left r (by omega))] at hl
  rw [h0', h1', List.length_map] at hrt
  have hA : IsLevelList L.wgraph (m + r + 1) (lv (r + 1)) := by
    rw [Nat.add_assoc]; exact h.isLevelList_left (r + 1) (by omega)
  have hB : IsLevelList L.wgraph (m + r + 1 + 1) (lv (r + 1 + 1)) := by
    rw [show m + r + 1 + 1 = m + (r + 1 + 1) by omega]
    exact h.isLevelList_left (r + 1 + 1) (by omega)
  have hA' : IsLevelList L.dual.wgraph (m + r + 1) (lv' (r + 1)) := by
    rw [Nat.add_assoc]; exact h.isLevelList_right (r + 1) (by omega)
  have hB' : IsLevelList L.dual.wgraph (m + r + 1 + 1) (lv' (r + 1 + 1)) := by
    rw [show m + r + 1 + 1 = m + (r + 1 + 1) by omega]
    exact h.isLevelList_right (r + 1 + 1) (by omega)
  obtain ⟨B, P, Q, n₁, n₂, n₃, hlev, hdown, hup, hP, hQ, hs⟩ :=
    exists_spoke_of_isOneArmSpoke (L.isGraded_wgraph hst) hA hB hl
  obtain ⟨hn, hdepth⟩ := oneLeaf_spoke_small hst hreal h4 h5 (by omega) hc n₁ n₂ n₃ hlev
    (fun w hw => hdown w hw) hup hP hQ hs (isStableDepth_of_isStableStep hA' hB' hrt)
  rcases hshape with hne | hvertex
  · exact hne (by omega)
  · obtain ⟨v, hv⟩ := exists_depth_ge_of_hasVertexFrom h hvertex
    have := hdepth v
    omega

end SmallIndexSubfactors
