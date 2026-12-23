import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Lemmas.GaussDiagram.ArcBalance
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Code
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Planar
import Mathlib.Data.ZMod.Basic

/-!
# Planar signed Gauss words are balanced

The code of a planar word carries the Gauss code of the word, so the balance of the arcs of a
planar code says that the two loops at every crossing of the word meet algebraically zero times.
It follows that the two visits of a crossing are at positions of different parity.

* `VolumeConjecture.Expansion.SignedWord.IsCodeOf.isBalanced`: the shadow of the word is balanced.
* `VolumeConjecture.Expansion.SignedWord.IsCodeOf.pairing_parity`: partners differ in parity.
-/

namespace VolumeConjecture.Expansion.SignedWord

open Diagram Reidemeister
open scoped Manifold

variable {W : SignedWord}

/-- The Gauss code of the planar code of a Gauss diagram is that Gauss diagram. -/
theorem nxt_gaussOfPD (G : Canon.GaussDiagram) (hG : G.toLinkDiagram.IsPlanar)
    (q : Fin G.numArrows × Bool) :
    (gaussOfPD (PD.ofUnoriented G.toLinkDiagram.toUnorientedDiagram hG)
      (PD.ofLinkOrientation G.toLinkDiagram hG)).nxt q = G.next q := by
  set P := PD.ofUnoriented G.toLinkDiagram.toUnorientedDiagram hG
  set o := PD.ofLinkOrientation G.toLinkDiagram hG
  have key : ∀ r : Fin G.numArrows × Bool, o.out (G.outEnd r) = true ∧
      pdPassage P (G.outEnd r) = r ∧ pdPassage P (G.inEnd r) = r := fun r => by
    obtain ⟨a, b⟩ := r
    refine ⟨?_, Prod.ext rfl ?_, Prod.ext rfl ?_⟩
    · show G.toLinkDiagram.isOutgoing (G.outEnd (a, b)) = true
      cases b <;> cases h : G.isPositive a <;>
        simp [Canon.LinkDiagram.isOutgoing, Canon.GaussDiagram.outEnd,
          Canon.GaussDiagram.toLinkDiagram, h]
    · show PD.overOfOdd (fun _ => true) (G.outEnd (a, b)) = b
      simp only [Canon.GaussDiagram.outEnd]
      generalize G.isPositive a = p
      cases b <;> cases p <;> rfl
    · show PD.overOfOdd (fun _ => true) (G.inEnd (a, b)) = b
      simp only [Canon.GaussDiagram.inEnd]
      generalize G.isPositive a = p
      cases b <;> cases p <;> rfl
  conv_lhs => rw [← (key q).2.1, gaussOfPD_nxt_pdPassage P o _ (key q).1]
  exact (congrArg (pdPassage P) (G.edgeFun_outEnd q)).trans (key (G.next q)).2.2

/-- A signed count over the positions of a valid word, visit by visit. -/
theorem Valid.sum_position (h : W.Valid) {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ∑ i ∈ Finset.range (2 * W.size), F i = ∑ v, F (W.position v) := by
  symm
  refine Finset.sum_bij (fun v _ => W.position v) (fun v _ => Finset.mem_range.2 (h.position_lt v))
    (fun v _ w _ hvw => h.position_injective hvw) (fun i hi => ?_) fun v _ => rfl
  obtain ⟨v, hv⟩ := h.exists_position_eq (Finset.mem_range.1 hi)
  exact ⟨v, Finset.mem_univ _, hv⟩

/-- **A planar word is balanced.** -/
theorem Valid.isBalanced (h : W.Valid) (hP : W.diagram.IsPlanar) :
    IsBalanced W.pairing W.senses := by
  have hpl : W.pairing.length = 2 * W.size := by simp [pairing, h.length_word]
  intro k hk hkb
  rw [hpl] at hk
  obtain ⟨⟨c, β⟩, rfl⟩ := h.exists_position_eq hk
  rw [h.getD_pairing] at hkb
  set a := W.position (c, β) with ha
  set b := W.position (c, !β) with hb
  have hbn : b < 2 * W.size := h.position_lt _
  set P := PD.ofUnoriented W.diagram.toUnorientedDiagram hP
  set o := PD.ofLinkOrientation W.diagram hP
  let S : Fin W.size × Bool → Prop := fun q => a ≤ W.position q ∧ W.position q < b
  classical
  have hbal := (P.isPlanar).sum_sign_arc o S c β ⟨le_rfl, hkb⟩ (fun hS => lt_irrefl _ hS.2)
    fun (q : Fin W.size × Bool) => by
      have hn : (gaussOfPD P o).nxt q = W.gauss.next q := nxt_gaussOfPD W.gauss hP q
      have hp := h.position_next q
      rw [hn]
      have hne : W.gauss.next q = (c, β) ↔ W.position (W.gauss.next q) = a :=
        ⟨fun h' => by rw [h', ha], fun h' => h.position_injective h'⟩
      have hnb : W.gauss.next q = (c, !β) ↔ W.position (W.gauss.next q) = b :=
        ⟨fun h' => by rw [h', hb], fun h' => h.position_injective h'⟩
      refine Iff.trans ?_ (or_congr (and_congr Iff.rfl (not_congr hne.symm)) hnb.symm)
      simp only [S]
      generalize W.position (W.gauss.next q) = z at hp ⊢
      subst hp
      have := h.position_lt q
      rcases Nat.lt_or_ge (W.position q + 1) (2 * W.size) with hl | hl
      · rw [Nat.mod_eq_of_lt hl]
        omega
      · rw [show W.position q + 1 = 2 * W.size by omega, Nat.mod_self]
        omega
  rw [Finset.sum_filter, Finset.sum_filter, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hbal
  rw [loopSum, hpl, show W.pairing.getD a 0 = b from h.getD_pairing c β,
    ← List.sum_toFinset _ (List.nodup_range.filter _), List.toFinset_filter, List.toFinset_range,
    Finset.sum_filter, h.sum_position, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun d _ => ?_).trans hbal
  rw [Fintype.sum_bool, sub_eq_add_neg]
  have hterm : ∀ u : Bool,
      (if (decide (a < W.position (d, u) ∧ W.position (d, u) < b) &&
          decide (W.pairing.getD (W.position (d, u)) 0 < a ∨
            b < W.pairing.getD (W.position (d, u)) 0)) = true then
        (if (decide (W.position (d, u) < W.pairing.getD (W.position (d, u)) 0) ==
            W.senses.getD (chordIndex W.pairing (W.position (d, u))) false) = true
          then (1 : ℤ) else -1) else 0) =
      if d ≠ c ∧ S (d, u) ∧ ¬ S (d, !u) then (if u then P.sign o d else -P.sign o d) else 0 := by
    intro u
    rw [h.getD_pairing]
    refine ite_congr (propext ?_) (fun _ => ?_) fun _ => rfl
    · simp only [S, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun hdc => ?_, ⟨h1.1.le, h1.2⟩, by omega⟩
        subst hdc
        rcases Bool.eq_or_eq_not u β with rfl | rfl
        · omega
        · omega
      · rintro ⟨hdc, ⟨h1, h2⟩, h3⟩
        have h4 : W.position (d, u) ≠ a := fun h' =>
          hdc (congrArg Prod.fst (h.position_injective h'))
        have h5 : W.position (d, !u) ≠ b := fun h' =>
          hdc (congrArg Prod.fst (h.position_injective h'))
        exact ⟨⟨by omega, h2⟩, by omega⟩
    · rw [h.getD_senses]
      have hsign : P.sign o d = if W.signs[d] = true then 1 else -1 :=
        PD.sign_ofLinkOrientation W.diagram hP d
      rw [hsign]
      generalize W.signs[d] = s
      by_cases hlt : W.position (d, u) < W.position (d, !u) <;>
        simp only [hlt, decide_true, decide_false, if_true, if_false] <;>
        cases s <;> cases u <;> simp
  rw [hterm, hterm]
  simp only [Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false]
  split_ifs <;> first | (simp; done) | tauto

/-- **In a planar word the two visits of a crossing have positions of different parity.** -/
theorem Valid.pairing_parity (h : W.Valid) (hP : W.diagram.IsPlanar) {k : ℕ}
    (hk : k < W.word.length) : W.pairing.getD k 0 % 2 ≠ k % 2 := by
  rw [h.length_word] at hk
  obtain ⟨⟨c, β⟩, rfl⟩ := h.exists_position_eq hk
  wlog hkb : W.position (c, β) < W.position (c, !β) generalizing β
  · have hne : W.position (c, β) ≠ W.position (c, !β) := fun he => by
      simpa using h.position_injective he
    have := this (!β) (h.position_lt _) (by rw [Bool.not_not]; omega)
    rw [h.getD_pairing, Bool.not_not] at this
    rw [h.getD_pairing]
    exact fun h' => this h'.symm
  have hpl : W.pairing.length = 2 * W.size := by simp [pairing, h.length_word]
  have hbal : loopSum W.pairing W.senses (W.position (c, β)) = 0 :=
    h.isBalanced hP _ (by rw [hpl]; exact hk) (by rw [h.getD_pairing]; exact hkb)
  rw [h.getD_pairing]
  set a := W.position (c, β) with ha
  set b := W.position (c, !β) with hb
  have hbn : b < 2 * W.size := h.position_lt _
  rw [loopSum, hpl, show W.pairing.getD a 0 = b from h.getD_pairing c β,
    ← List.sum_toFinset _ (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range] at hbal
  have h1 := congrArg (fun z : ℤ => (z : ZMod 2)) hbal
  have e1 : ∀ (q : Prop) [Decidable q], ((if q then 1 else -1 : ℤ) : ZMod 2) = 1 := fun q _ => by
    split_ifs <;> decide
  simp only [Int.cast_sum, Int.cast_zero, e1] at h1
  have hinv : ∀ i < 2 * W.size, W.pairing.getD (W.pairing.getD i 0) 0 = i ∧
      W.pairing.getD i 0 ≠ i ∧ W.pairing.getD i 0 < 2 * W.size := fun i hi => by
    obtain ⟨⟨d, u⟩, rfl⟩ := h.exists_position_eq hi
    rw [h.getD_pairing, h.getD_pairing, Bool.not_not]
    exact ⟨rfl, fun he => by simpa using h.position_injective he, h.position_lt _⟩
  have h2 : ∑ i ∈ (Finset.Ioo a b).filter fun i => a < W.pairing.getD i 0 ∧ W.pairing.getD i 0 < b,
      (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun i _ => W.pairing.getD i 0) (fun _ _ => by decide)
      (fun i hi _ => ?_) (fun i hi => ?_) fun i hi => ?_
    all_goals
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hi ⊢
      obtain ⟨hi1, hi2, -⟩ := hinv i (by omega)
    · exact hi2
    · rw [hi1]; exact ⟨hi.2, hi.1⟩
    · exact hi1
  have h3 : ((Finset.Ioo a b).card : ZMod 2) = 0 := by
    rw [← Finset.card_filter_add_card_filter_not (s := Finset.Ioo a b)
      fun i => a < W.pairing.getD i 0 ∧ W.pairing.getD i 0 < b, Nat.cast_add]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1 h2
    rw [h2, zero_add, ← h1]
    congr 1
    refine congrArg Finset.card (Finset.ext fun i => ?_)
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hi'⟩
      obtain ⟨hi1, -, -⟩ := hinv i (by omega)
      have hab : W.pairing.getD a 0 = b := h.getD_pairing c β
      obtain ⟨hba, -, -⟩ := hinv a hk
      rw [hab] at hba
      refine ⟨by omega, hi, ?_⟩
      have h4 : W.pairing.getD i 0 ≠ a := fun h' => by rw [h', hab] at hi1; omega
      have h5 : W.pairing.getD i 0 ≠ b := fun h' => by rw [h', hba] at hi1; omega
      omega
    · rintro ⟨hi, hi', hi''⟩
      exact ⟨hi', by omega⟩
  rw [Nat.card_Ioo, ZMod.natCast_eq_zero_iff_even] at h3
  obtain ⟨r, hr⟩ := h3
  omega

/-- The shadow of a word of a knot diagram is balanced. -/
theorem IsCodeOf.isBalanced
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : W.IsCodeOf K) : IsBalanced W.pairing W.senses :=
  let ⟨hv, _, hL, _⟩ := h
  hv.isBalanced hL.isPlanar

/-- In the word of a knot diagram the visits of a crossing have positions of different parity. -/
theorem IsCodeOf.pairing_parity
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : W.IsCodeOf K) {k : ℕ} (hk : k < W.word.length) : W.pairing.getD k 0 % 2 ≠ k % 2 :=
  let ⟨hv, _, hL, _⟩ := h
  hv.pairing_parity hL.isPlanar hk

end VolumeConjecture.Expansion.SignedWord
