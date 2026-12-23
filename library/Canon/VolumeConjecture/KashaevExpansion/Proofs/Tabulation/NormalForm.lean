import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Balance
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.FromCode
import Mathlib.Data.List.Lex
import Mathlib.Data.Set.Finite.List

/-!
# The words of least diagrams in normal form

* `VolumeConjecture.Expansion.SignedWord.valid_ofShadow`, `pairing_ofShadow`, `senses_ofShadow`:
  the word of a shadow has that shadow.
* `VolumeConjecture.Expansion.SignedWord.Valid.isIso_ofShadow`: a word is, up to the numbers of
  its crossings, the word of its shadow.
* `VolumeConjecture.Expansion.SignedWord.exists_ofShadow_isCodeOf`: a knot has a least diagram
  whose word comes from a shadow with a least pairing.
-/

open scoped Manifold

namespace VolumeConjecture.Expansion.SignedWord

open Canon Knot

variable {W W' : SignedWord} {n : ℕ} {p : List ℕ}

/-- A list that exchanges the positions `0, …, 2 n - 1` in pairs. -/
def IsPairing (n : ℕ) (p : List ℕ) : Prop :=
  p.length = 2 * n ∧
    ∀ k < 2 * n, p.getD k 0 < 2 * n ∧ p.getD (p.getD k 0) 0 = k ∧ p.getD k 0 ≠ k

/-- A shadow pairing exchanges the positions in pairs. -/
theorem IsShadowPairing.isPairing (h : IsShadowPairing n p) : IsPairing n p :=
  ⟨h.1, fun k hk => ⟨(h.2 k hk).1, (h.2 k hk).2.1, fun he =>
    (h.2 k hk).2.2.1 (congrArg (· % 2) he)⟩⟩

/-- The positions of the first visits. -/
def firstEnds (p : List ℕ) : List ℕ := (List.range p.length).filter fun k => k < p.getD k 0

/-- The first visits are listed with increasing positions. -/
theorem nodup_firstEnds (p : List ℕ) : (firstEnds p).Nodup := List.nodup_range.filter _

namespace IsPairing

variable (h : IsPairing n p)

include h

/-- A position is a first visit when its partner comes later. -/
theorem mem_firstEnds {k : ℕ} : k ∈ firstEnds p ↔ k < 2 * n ∧ k < p.getD k 0 := by
  simp [firstEnds, h.1]

/-- The two visits of a crossing have one index. -/
theorem chordIndex_partner {k : ℕ} (hk : k < 2 * n) :
    chordIndex p (p.getD k 0) = chordIndex p k := by
  rw [chordIndex, chordIndex, (h.2 k hk).2.1, min_comm]

/-- The index of a crossing counts the first visits before it. -/
theorem firstEnds_chordIndex {k : ℕ} (hk : k < 2 * n) :
    chordIndex p k < (firstEnds p).length ∧
      (firstEnds p).getD (chordIndex p k) 0 = min k (p.getD k 0) := by
  obtain ⟨hlt, hinv, hne⟩ := h.2 k hk
  generalize hi : min k (p.getD k 0) = i
  have hi2 : i < 2 * n := by omega
  have hfirst : i < p.getD i 0 := by
    rcases Nat.le_total k (p.getD k 0) with hle | hle
    · rw [min_eq_left hle] at hi
      subst hi
      omega
    · rw [min_eq_right hle] at hi
      subst hi
      omega
  have hsplit : firstEnds p =
      ((List.range i).filter fun j => j < p.getD j 0) ++ i ::
        (((List.range (2 * n - i - 1)).map (i + 1 + ·)).filter fun j => j < p.getD j 0) := by
    rw [firstEnds, h.1, show 2 * n = (i + 1) + (2 * n - i - 1) by omega, List.range_add,
      List.range_succ, List.filter_append, List.filter_append,
      show i + 1 + (2 * n - i - 1) - i - 1 = 2 * n - i - 1 by omega,
      List.filter_cons_of_pos (p := fun k => decide (k < p.getD k 0)) (decide_eq_true hfirst),
      List.filter_nil, List.append_assoc,
      List.singleton_append]
  have hc : chordIndex p k = ((List.range i).filter fun j => j < p.getD j 0).length := by
    rw [chordIndex, hi, List.countP_eq_length_filter]
  rw [hc, hsplit]
  refine ⟨by simp, ?_⟩
  rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]

/-- Positions with one index are the two visits of one crossing. -/
theorem eq_or_eq_of_chordIndex {j k : ℕ} (hj : j < 2 * n) (hk : k < 2 * n)
    (he : chordIndex p j = chordIndex p k) : j = k ∨ j = p.getD k 0 := by
  have h1 := (h.firstEnds_chordIndex hj).2
  rw [he, (h.firstEnds_chordIndex hk).2] at h1
  obtain ⟨-, hjinv, -⟩ := h.2 j hj
  rcases min_choice k (p.getD k 0) with hmk | hmk <;>
    rcases min_choice j (p.getD j 0) with hmj | hmj <;> rw [hmk, hmj] at h1
  · exact .inl h1.symm
  · exact .inr (by rw [h1, hjinv])
  · exact .inr h1.symm
  · exact .inl (by rw [← hjinv, ← h1, (h.2 k hk).2.1])

/-- There are `n` first visits. -/
theorem length_firstEnds : (firstEnds p).length = n := by
  have hperm : (firstEnds p ++ (firstEnds p).map fun k => p.getD k 0).Perm
      (List.range (2 * n)) := by
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).2 fun x => ?_
    · refine List.nodup_append'.2 ⟨nodup_firstEnds p, ?_, ?_⟩
      · refine (nodup_firstEnds p).map_on fun a ha b hb hab => ?_
        rw [← (h.2 a (h.mem_firstEnds.1 ha).1).2.1, hab,
          (h.2 b (h.mem_firstEnds.1 hb).1).2.1]
      · intro a ha hb
        obtain ⟨b, hb₂, rfl⟩ := List.mem_map.1 hb
        have hb' := h.mem_firstEnds.1 hb₂
        have ha' := (h.mem_firstEnds.1 ha).2
        rw [(h.2 b hb'.1).2.1] at ha'
        omega
    · rw [List.mem_append, List.mem_map, List.mem_range]
      constructor
      · rintro (hx | ⟨b, hb, rfl⟩)
        · exact (h.mem_firstEnds.1 hx).1
        · exact (h.2 b (h.mem_firstEnds.1 hb).1).1
      · intro hx
        obtain ⟨hlt, hinv, hne⟩ := h.2 x hx
        rcases Nat.lt_or_gt_of_ne hne with hlx | hlx
        · exact .inr ⟨p.getD x 0, h.mem_firstEnds.2 ⟨hlt, hinv.symm ▸ hlx⟩, hinv⟩
        · exact .inl (h.mem_firstEnds.2 ⟨hx, hlx⟩)
  have := hperm.length_eq
  simp only [List.length_append, List.length_map, List.length_range] at this
  omega

/-- The index of a crossing is less than the number of crossings. -/
theorem chordIndex_lt {k : ℕ} (hk : k < 2 * n) : chordIndex p k < n :=
  (h.firstEnds_chordIndex hk).1.trans_eq h.length_firstEnds

/-- The first visit of the crossing with a given index. -/
theorem firstEnds_spec {j : ℕ} (hj : j < n) :
    (firstEnds p).getD j 0 < 2 * n ∧
      (firstEnds p).getD j 0 < p.getD ((firstEnds p).getD j 0) 0 ∧
      chordIndex p ((firstEnds p).getD j 0) = j := by
  have hj' : j < (firstEnds p).length := h.length_firstEnds.symm ▸ hj
  have hm : (firstEnds p).getD j 0 ∈ firstEnds p := by
    rw [List.getD_eq_getElem _ _ hj']
    exact List.getElem_mem hj'
  obtain ⟨hlt, hfirst⟩ := h.mem_firstEnds.1 hm
  refine ⟨hlt, hfirst, ?_⟩
  obtain ⟨h1, h2⟩ := h.firstEnds_chordIndex hlt
  rw [min_eq_left hfirst.le, List.getD_eq_getElem _ _ h1] at h2
  exact (nodup_firstEnds p).getElem_inj_iff.1 (h2.trans (List.getD_eq_getElem _ _ hj'))

variable {t o : List Bool} (ht : t.length = n) (ho : o.length = n)

include ht ho

omit h in
/-- The word of a shadow has as many crossings as the pairing. -/
theorem size_ofShadow : (ofShadow p t o).size = n := by
  simp [SignedWord.size, ofShadow, ht, ho]

omit ht ho in
/-- The entry at a position of the word of a shadow. -/
theorem word_ofShadow {k : ℕ} (hk : k < 2 * n) :
    (ofShadow p t o).word.getD k 0 / 2 = chordIndex p k ∧
      ((ofShadow p t o).word.getD k 0 % 2 = 1 ↔
        (decide (k < p.getD k 0) == o.getD (chordIndex p k) false) = true) := by
  rw [List.getD_eq_getElem _ _ (by simp [ofShadow, h.1, hk])]
  simp only [ofShadow, List.getElem_map, List.getElem_range]
  split_ifs with hb
  · exact ⟨by omega, iff_of_true (by omega) hb⟩
  · exact ⟨by omega, iff_of_false (by omega) hb⟩

/-- The word of a shadow is valid. -/
theorem valid_ofShadow : (ofShadow p t o).Valid := by
  have hlen : (ofShadow p t o).word.length = 2 * n := by simp [ofShadow, h.1]
  have hget : ∀ k (hk : k < (ofShadow p t o).word.length),
      (ofShadow p t o).word[k] = (ofShadow p t o).word.getD k 0 := fun k hk =>
    (List.getD_eq_getElem _ _ hk).symm
  rw [Valid, size_ofShadow ht ho]
  refine (List.perm_ext_iff_of_nodup (List.nodup_iff_injective_get.2 fun a b hab => ?_)
    List.nodup_range).2 fun x => ?_
  · have ha : (a : ℕ) < 2 * n := by omega
    have hb : (b : ℕ) < 2 * n := by omega
    simp only [List.get_eq_getElem, hget] at hab
    obtain ⟨ha1, ha2⟩ := word_ofShadow h (t := t) (o := o) ha
    obtain ⟨hb1, hb2⟩ := word_ofShadow h (t := t) (o := o) hb
    rw [hab] at ha1 ha2
    rcases h.eq_or_eq_of_chordIndex ha hb (ha1.symm.trans hb1) with he | he
    · exact Fin.ext he
    · have hiff := ha2.symm.trans hb2
      rw [he, (h.2 b hb).2.1, h.chordIndex_partner hb] at hiff
      obtain ⟨-, -, hne⟩ := h.2 b hb
      rcases Nat.lt_or_gt_of_ne hne with hl | hl <;>
        · rw [decide_eq_false (Nat.lt_asymm hl), decide_eq_true hl] at hiff
          cases ho' : o.getD (chordIndex p b) false <;> rw [ho'] at hiff <;>
            simp [-List.getD_eq_getElem?_getD] at hiff
  · rw [List.mem_range]
    constructor
    · intro hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
      have h1 := (word_ofShadow h (t := t) (o := o) (hlen ▸ hk)).1
      have h2 := h.chordIndex_lt (hlen ▸ hk)
      rw [hget]
      omega
    · intro hx
      obtain ⟨hlt, hfirst, hci⟩ := h.firstEnds_spec (j := x / 2) (by omega)
      generalize (firstEnds p).getD (x / 2) 0 = k at hlt hfirst hci
      obtain ⟨hk1, hinv, -⟩ := h.2 k hlt
      obtain ⟨ha1, ha2⟩ := word_ofShadow h (t := t) (o := o) hlt
      obtain ⟨hb1, hb2⟩ := word_ofShadow h (t := t) (o := o) hk1
      rw [hci] at ha1 ha2
      rw [h.chordIndex_partner hlt, hci] at hb1 hb2
      rw [decide_eq_true hfirst] at ha2
      rw [hinv, decide_eq_false (Nat.lt_asymm hfirst)] at hb2
      rw [List.mem_iff_getElem]
      cases ho' : o.getD (x / 2) false <;> rw [ho'] at ha2 hb2 <;>
        simp [-List.getD_eq_getElem?_getD] at ha2 hb2
      · rcases Nat.mod_two_eq_zero_or_one x with h0 | h0
        · exact ⟨k, hlen.symm ▸ hlt, by rw [hget]; omega⟩
        · exact ⟨_, hlen.symm ▸ hk1, by rw [hget]; omega⟩
      · rcases Nat.mod_two_eq_zero_or_one x with h0 | h0
        · exact ⟨_, hlen.symm ▸ hk1, by rw [hget]; omega⟩
        · exact ⟨k, hlen.symm ▸ hlt, by rw [hget]; omega⟩

end IsPairing

/-- The number of the other visit of the same crossing. -/
def mate (x : ℕ) : ℕ := if x % 2 = 0 then x + 1 else x - 1

/-- The other visit is at the same crossing and of the other strand. -/
theorem mate_spec (x : ℕ) : mate x / 2 = x / 2 ∧ (mate x % 2 = 1 ↔ x % 2 = 0) := by
  unfold mate
  split_ifs <;> omega

/-- The pairing of a word has one entry for every position. -/
theorem length_pairing (W : SignedWord) : W.pairing.length = W.word.length := by simp [pairing]

/-- Two positions with the two visits of a crossing are paired. -/
theorem Valid.pairing_eq (hv : W.Valid) {j k : ℕ} (hj : j < W.word.length)
    (hk : k < W.word.length) (h : W.word.getD j 0 = mate (W.word.getD k 0)) :
    W.pairing.getD k 0 = j := by
  rw [List.getD_eq_getElem _ _ (W.length_pairing.symm ▸ hk)]
  simp only [pairing, List.getElem_map]
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk, mate] at h
  rw [← h, hv.nodup.idxOf_getElem]

/-- The partner of a position holds the other visit. -/
theorem Valid.word_pairing (hv : W.Valid) {k : ℕ} (hk : k < W.word.length) :
    W.pairing.getD k 0 < W.word.length ∧
      W.word.getD (W.pairing.getD k 0) 0 = mate (W.word.getD k 0) := by
  have hm : mate (W.word.getD k 0) ∈ W.word := by
    rw [hv.mem_iff, List.mem_range]
    have hx := hv.mem_iff.1 (List.getElem_mem hk)
    rw [List.mem_range] at hx
    rw [List.getD_eq_getElem _ _ hk]
    have := (mate_spec W.word[k]).1
    omega
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 hm
  rw [← List.getD_eq_getElem _ 0 hj] at he
  rw [hv.pairing_eq hj hk he]
  exact ⟨hj, he⟩

/-- The pairing of a valid word exchanges the positions in pairs. -/
theorem Valid.isPairing (hv : W.Valid) : IsPairing W.size W.pairing := by
  refine ⟨W.length_pairing.trans hv.length_word, fun k hk => ?_⟩
  rw [← hv.length_word] at hk ⊢
  obtain ⟨hlt, he⟩ := hv.word_pairing hk
  have hs := mate_spec (W.word.getD k 0)
  refine ⟨hlt, hv.pairing_eq hk hlt ?_, fun heq => ?_⟩
  · rw [he]
    unfold mate
    split_ifs <;> omega
  · rw [heq] at he
    rw [← he] at hs
    omega

/-- The word of a shadow has its pairing. -/
theorem IsPairing.pairing_ofShadow {t o : List Bool} (h : IsPairing n p) (ht : t.length = n)
    (ho : o.length = n) : (ofShadow p t o).pairing = p := by
  have hlen : (ofShadow p t o).word.length = 2 * n := by simp [ofShadow, h.1]
  refine List.ext_getElem (by rw [length_pairing, hlen, h.1]) fun k hk hk' => ?_
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]
  have hk2 : k < 2 * n := h.1 ▸ hk'
  obtain ⟨hlt, hinv, hne⟩ := h.2 k hk2
  refine (h.valid_ofShadow ht ho).pairing_eq (hlen.symm ▸ hlt) (hlen.symm ▸ hk2) ?_
  obtain ⟨ha1, ha2⟩ := h.word_ofShadow (t := t) (o := o) hk2
  obtain ⟨hb1, hb2⟩ := h.word_ofShadow (t := t) (o := o) hlt
  rw [h.chordIndex_partner hk2] at hb1 hb2
  rw [hinv] at hb2
  obtain ⟨hs1, hs2⟩ := mate_spec ((ofShadow p t o).word.getD k 0)
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · rw [decide_eq_false (Nat.lt_asymm hl)] at ha2
    rw [decide_eq_true hl] at hb2
    cases ho' : o.getD (chordIndex p k) false <;> rw [ho'] at ha2 hb2 <;>
      simp [-List.getD_eq_getElem?_getD] at ha2 hb2 <;> omega
  · rw [decide_eq_false (Nat.lt_asymm hl)] at hb2
    rw [decide_eq_true hl] at ha2
    cases ho' : o.getD (chordIndex p k) false <;> rw [ho'] at ha2 hb2 <;>
      simp [-List.getD_eq_getElem?_getD] at ha2 hb2 <;> omega

/-- The word of a shadow has its senses. -/
theorem IsPairing.senses_ofShadow {t o : List Bool} (h : IsPairing n p) (ht : t.length = n)
    (ho : o.length = n) : (ofShadow p t o).senses = t := by
  have hlen : (ofShadow p t o).word.length = p.length := by simp [ofShadow]
  rw [senses, h.pairing_ofShadow ht ho, hlen]
  refine List.ext_getElem (by rw [List.length_map]; exact h.length_firstEnds.trans ht.symm)
    fun j hj hj' => ?_
  have hjn : j < n := ht ▸ hj'
  obtain ⟨hlt, hfirst, hci⟩ := h.firstEnds_spec hjn
  simp only [List.getElem_map]
  rw [show ((List.range p.length).filter fun k => k < p.getD k 0)[j]'(by simpa using hj) =
    (firstEnds p).getD j 0 from (List.getD_eq_getElem _ _ _).symm]
  obtain ⟨ha1, ha2⟩ := h.word_ofShadow (t := t) (o := o) hlt
  rw [hci] at ha1 ha2
  rw [decide_eq_true hfirst] at ha2
  have hb : decide ((ofShadow p t o).word.getD ((firstEnds p).getD j 0) 0 % 2 = 1) =
      o.getD j false := by
    cases ho' : o.getD j false <;> rw [ho'] at ha2 <;>
      simp [-List.getD_eq_getElem?_getD] at ha2 ⊢ <;> omega
  rw [ha1, hb]
  simp only [ofShadow, List.getD_eq_getElem _ _ (show j < (List.zipWith (· == ·) t o).length by
    simp [ht, ho, hjn]), List.getElem_zipWith, List.getD_eq_getElem _ _ (ho.symm ▸ hjn)]
  cases t[j] <;> cases o[j] <;> rfl

/-- **A word is the word of its shadow, up to the numbers of the crossings.** -/
theorem Valid.isIso_ofShadow (hv : W.Valid) :
    let o := (firstEnds W.pairing).map fun k => decide (W.word.getD k 0 % 2 = 1)
    W.senses.length = W.size ∧ o.length = W.size ∧
      W.gauss.IsIso (ofShadow W.pairing W.senses o).gauss := by
  intro o
  have h := hv.isPairing
  have hsenses : W.senses = (firstEnds W.pairing).map fun k =>
      W.signs.getD (W.word.getD k 0 / 2) false == decide (W.word.getD k 0 % 2 = 1) := by
    rw [senses, firstEnds, W.length_pairing]
  have ht : W.senses.length = W.size := by rw [hsenses, List.length_map, h.length_firstEnds]
  have ho : o.length = W.size := by simp [o, h.length_firstEnds]
  refine ⟨ht, ho, ?_⟩
  generalize hW' : ofShadow W.pairing W.senses o = W'
  have hv' : W'.Valid := hW' ▸ h.valid_ofShadow ht ho
  have hs : W'.size = W.size := hW' ▸ IsPairing.size_ofShadow ht ho
  have hm : W.word.length = 2 * W.size := hv.length_word
  have key : ∀ k < 2 * W.size, W'.word.getD k 0 / 2 = chordIndex W.pairing k ∧
      (W'.word.getD k 0 % 2 = 1 ↔ W.word.getD k 0 % 2 = 1) := by
    intro k hk
    subst hW'
    obtain ⟨h1, h2⟩ := h.word_ofShadow (t := W.senses) (o := o) hk
    refine ⟨h1, h2.trans ?_⟩
    obtain ⟨hlt, hinv, hne⟩ := h.2 k hk
    have hget : o.getD (chordIndex W.pairing k) false =
        decide (W.word.getD (min k (W.pairing.getD k 0)) 0 % 2 = 1) := by
      have := h.firstEnds_chordIndex hk
      rw [List.getD_eq_getElem _ _ (by simp [o, this.1])]
      simp only [o, List.getElem_map, ← this.2, List.getD_eq_getElem _ _ this.1]
    rw [hget]
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · rw [min_eq_right hl.le, decide_eq_false (Nat.lt_asymm hl), (hv.word_pairing (hm ▸ hk)).2]
      simp [(mate_spec _).2]
    · rw [min_eq_left hl.le, decide_eq_true hl]
      simp
  let index : Fin W.size → Fin W'.size := fun c =>
    ⟨chordIndex W.pairing (W.word.idxOf (2 * c.1)), hs.symm ▸ h.chordIndex_lt (by
      rw [← hm, List.idxOf_lt_length_iff, hv.mem_iff, List.mem_range]
      omega)⟩
  have hindex : ∀ k < 2 * W.size, ∀ hc : W.word.getD k 0 / 2 < W.size,
      (index ⟨W.word.getD k 0 / 2, hc⟩ : ℕ) = chordIndex W.pairing k := by
    intro k hk hc
    show chordIndex W.pairing (W.word.idxOf (2 * (W.word.getD k 0 / 2))) = _
    have hk' : k < W.word.length := hm ▸ hk
    rcases Nat.mod_two_eq_zero_or_one (W.word.getD k 0) with h0 | h0
    · rw [show 2 * (W.word.getD k 0 / 2) = W.word[k] by
        rw [List.getD_eq_getElem _ _ hk'] at h0 ⊢; omega, hv.nodup.idxOf_getElem]
    · have hp := hv.word_pairing hk'
      have hmate : mate (W.word.getD k 0) = 2 * (W.word.getD k 0 / 2) := by
        rw [mate, if_neg (by omega)]
        omega
      have hp2 := hp.2
      rw [List.getD_eq_getElem _ _ hp.1] at hp2
      rw [← hp2.trans hmate, hv.nodup.idxOf_getElem, h.chordIndex_partner hk]
  have hlt : ∀ k < 2 * W.size, W.word.getD k 0 / 2 < W.size := by
    intro k hk
    have := hv.mem_iff.1 (List.getElem_mem (hm.symm ▸ hk))
    rw [List.mem_range] at this
    rw [List.getD_eq_getElem _ _ (hm.symm ▸ hk)]
    omega
  have hsurj : Function.Surjective index := by
    rintro ⟨j, hj⟩
    obtain ⟨hk, -, hci⟩ := h.firstEnds_spec (hs ▸ hj)
    exact ⟨⟨_, hlt _ hk⟩, Fin.ext ((hindex _ hk _).trans hci)⟩
  let e : Fin W.size ≃ Fin W'.size := Equiv.ofBijective index
    ((Fintype.bijective_iff_surjective_and_card index).2 ⟨hsurj, by simp [hs]⟩)
  have hm' : W'.word.length = W.word.length := by rw [hv'.length_word, hm, hs]
  have hlen : W.visits.length = W.word.length := by rw [← hv.map_visits, List.length_map]
  have hlen' : W'.visits.length = W'.word.length := by rw [← hv'.map_visits, List.length_map]
  have hmap : ∀ k (hk : k < W.visits.length),
      W'.visits[k]'(hlen'.trans hm' ▸ hlen ▸ hk) = Prod.map e id W.visits[k] := by
    intro k hk
    have hk2 : k < 2 * W.size := hm ▸ hlen ▸ hk
    have hw : W.word.getD k 0 = visitCode W.visits[k] := by
      rw [List.getD_eq_getElem _ _ (hlen ▸ hk)]
      simp only [← hv.map_visits, List.getElem_map]
    have hw' : W'.word.getD k 0 = visitCode (W'.visits[k]'(hlen'.trans hm' ▸ hlen ▸ hk)) := by
      rw [List.getD_eq_getElem _ _ (hm'.symm ▸ hlen ▸ hk)]
      simp only [← hv'.map_visits, List.getElem_map]
    obtain ⟨h1, h2⟩ := key k hk2
    rw [hw'] at h1 h2
    rw [hw] at h2
    rw [visitCode_div_two _] at h1
    rw [visitCode_mod_two _, visitCode_mod_two _] at h2
    refine Prod.ext (Fin.ext (h1.trans ?_)) ?_
    · rw [← hindex k hk2 (hlt k hk2)]
      exact congrArg (fun c => (index c : ℕ)) (Fin.ext
        (show W.word.getD k 0 / 2 = ((W.visits[k]).1 : ℕ) by rw [hw, visitCode_div_two _]))
    · show _ = (W.visits[k]).2
      revert h2
      cases (W.visits[k]).2 <;> cases (W'.visits[k]'(hlen'.trans hm' ▸ hlen ▸ hk)).2 <;> simp
  refine ⟨by simp [hs], e, fun c => ?_, fun x => ?_⟩
  · show W'.signs[(e c : ℕ)] = W.signs[(c : ℕ)]
    have hc : (c : ℕ) < W.size := c.isLt
    obtain ⟨k, hk, hkc⟩ := List.mem_iff_getElem.1 (hv.mem_iff.2 (List.mem_range.2
      (show 2 * (c : ℕ) < 2 * W.size by omega)))
    have hk2 : k < 2 * W.size := hm ▸ hk
    obtain ⟨hj1, hj2⟩ := h.firstEnds_chordIndex hk2
    have he : (e c : ℕ) = chordIndex W.pairing k := by
      rw [← hindex k hk2 (hlt k hk2)]
      exact congrArg (fun d => (index d : ℕ)) (Fin.ext
        (show (c : ℕ) = W.word.getD k 0 / 2 by rw [List.getD_eq_getElem _ _ hk, hkc]; omega))
    subst hW'
    refine Eq.trans (getElem_congr rfl he (e c).isLt) ?_
    simp only [ofShadow, List.getElem_zipWith, hsenses, o, List.getElem_map]
    rw [← List.getD_eq_getElem (firstEnds W.pairing) 0, hj2]
    have hdiv : W.word.getD (min k (W.pairing.getD k 0)) 0 / 2 = c := by
      have hkc' : W.word.getD k 0 = 2 * c := (List.getD_eq_getElem _ _ hk).trans hkc
      rcases min_choice k (W.pairing.getD k 0) with hmin | hmin <;> rw [hmin]
      · omega
      · rw [(hv.word_pairing hk).2, (mate_spec _).1]
        omega
    rw [hdiv, List.getD_eq_getElem _ _ c.isLt]
    cases W.signs[(c : ℕ)] <;>
      cases decide (W.word.getD (min k (W.pairing.getD k 0)) 0 % 2 = 1) <;> rfl
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (hv.mem_visits x)
    refine (congrArg W'.gauss.next (hmap k hk).symm).trans
      ((hv'.gauss_next (by omega)).trans ?_)
    refine Eq.trans ?_ (congrArg (Prod.map e id) (hv.gauss_next hk)).symm
    refine Eq.trans ?_ (hmap _ _)
    congr 1
    rw [hlen', hm', hlen]

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- Words with one Gauss diagram are words of the same knots. -/
theorem IsCodeOf.of_isIso (h : W.IsCodeOf K) (hv : W'.Valid) (hi : W.gauss.IsIso W'.gauss) :
    W'.IsCodeOf K := by
  obtain ⟨-, L, hL, hK⟩ := h
  refine ⟨hv, L, hL.of_isIso (LinkDiagram.isIso_of_gaussDiagram ?_), hK⟩
  rwa [W.gaussDiagram_diagram, W'.gaussDiagram_diagram]

/-- The reversed code runs backwards along the circles. -/
theorem next_reverse (D : LinkDiagram) (v : Fin D.numCrossings × Bool) :
    D.reverse.gaussDiagram.next v = D.gaussDiagram.next.symm v := by
  show D.reverse.visitOfSlot ((D.rotate fun _ => 2).edge (v.1, D.reverse.outSlot v.1 v.2)) =
    D.visitOfSlot (D.edge (v.1, D.inSlot v.1 v.2))
  erw [UnorientedDiagram.rotate_edge]
  have hslot : D.reverse.outSlot v.1 v.2 + 2 = D.inSlot v.1 v.2 := by
    show (if v.2 then (if D.isPositive v.1 then (1 : Fin 4) else 3) else 2) + 2 = _
    cases v.2 <;> cases hp : D.isPositive v.1 <;> simp [LinkDiagram.inSlot, hp]
  rw [hslot]
  generalize D.edge (v.1, D.inSlot v.1 v.2) = y
  obtain ⟨c, s⟩ := y
  exact Prod.ext rfl ((by decide : ∀ u : Fin 4,
    ![false, true, false, true] (u - 2) = ![false, true, false, true] u) s)

/-- A word read backwards is a word of the same knot, as the direction is free. -/
theorem IsCodeOf.reverse {U : SignedWord} (h : W.IsCodeOf K) (hv : U.Valid)
    (hsigns : U.signs = W.signs) (hword : U.word = W.word.reverse) : U.IsCodeOf K := by
  obtain ⟨w, s⟩ := U
  dsimp only at hsigns hword
  subst hsigns hword
  obtain ⟨hW, L, hL, hK⟩ := h
  refine ⟨hv, L.reverse, ?_, ?_⟩
  · rw [Link.toPeriodOne_reverse]
    refine hL.reverse.of_isIso (LinkDiagram.isIso_of_gaussDiagram
      ⟨rfl, Equiv.refl _, fun _ => rfl, fun x => ?_⟩)
    refine (GaussDiagram.gaussDiagram_toLinkDiagram_next
      (SignedWord.gauss ⟨W.word.reverse, W.signs⟩) x).trans ?_
    show List.formPerm _ x = W.diagram.reverse.gaussDiagram.next x
    rw [visits_eq (W := ⟨W.word.reverse, W.signs⟩) (l := W.visits.reverse)
      (by rw [List.map_reverse, hW.map_visits])]
    refine (congrArg (fun q : Equiv.Perm (Fin W.size × Bool) => q x)
      (List.formPerm_reverse W.visits)).trans (Eq.trans ?_ (next_reverse W.diagram x).symm)
    exact (congrArg (fun q : Equiv.Perm (Fin W.size × Bool) => q.symm x)
      (Equiv.ext fun y => W.gauss.gaussDiagram_toLinkDiagram_next y)).symm
  · have hrr : L.reverse.reverse = L :=
      Link.ext fun i t => congrArg (L i) (Link.flip_flip true t)
    rw [← Link.toSphere_reverse, hrr, Or.comm]
    exact hK

/-- Moving the start of a word gives a word of the same knot. -/
theorem IsCodeOf.rotate (h : W.IsCodeOf K) (r : ℕ) :
    (⟨W.word.rotate r, W.signs⟩ : SignedWord).IsCodeOf K := by
  have hvis : (⟨W.word.rotate r, W.signs⟩ : SignedWord).visits = W.visits.rotate r :=
    visits_eq (by rw [List.map_rotate, h.1.map_visits])
  refine h.of_isIso ((W.word.rotate_perm r).trans h.1)
    ⟨rfl, Equiv.refl _, fun _ => rfl, fun x => ?_⟩
  show List.formPerm _ x = W.visits.formPerm x
  rw [hvis]
  exact congrArg (fun q => q x) (List.formPerm_rotate _ h.1.visits_nodup r)

/-- Going back from a position twice gives the position. -/
theorem back_back {m r x : ℕ} (hr : r < m) (hx : x < m) :
    (r + m - (r + m - x) % m) % m = x := by
  rcases le_or_gt x r with hle | hgt
  · rw [show r + m - x = r - x + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (a := r - x) (by omega), show r + m - (r - x) = x + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · rw [Nat.mod_eq_of_lt (a := r + m - x) (by omega), show r + m - (r + m - x) = x by omega,
      Nat.mod_eq_of_lt hx]

/-- **A moved pairing is the pairing of a word of the same knot.** -/
theorem IsCodeOf.exists_movedPairing (h : W.IsCodeOf K) {r : ℕ} (hr : r < W.word.length)
    (backwards : Bool) :
    ∃ U : SignedWord, U.IsCodeOf K ∧ U.size = W.size ∧
      U.pairing = movedPairing W.pairing r backwards := by
  have hv := h.1
  generalize hm : W.word.length = m at hr
  have main : ∀ (U : SignedWord) (place back : ℕ → ℕ), U.IsCodeOf K → U.signs = W.signs →
      (∀ k < m, place k < m ∧ back k < m ∧ place (back k) = k) →
      (∀ k < m, U.word.getD k 0 = W.word.getD (place k) 0) →
      (∀ k < m, (movedPairing W.pairing r backwards).getD k 0 =
        back (W.pairing.getD (place k) 0)) →
      ∃ U : SignedWord, U.IsCodeOf K ∧ U.size = W.size ∧
        U.pairing = movedPairing W.pairing r backwards := by
    intro U place back hU hsigns hplace hword hmoved
    refine ⟨U, hU, congrArg List.length hsigns, ?_⟩
    have hmU : U.word.length = m := by
      rw [hU.1.length_word, show U.size = W.size from congrArg List.length hsigns,
        ← hv.length_word, hm]
    have hml : (movedPairing W.pairing r backwards).length = m := by
      simp [movedPairing, W.length_pairing, hm]
    refine List.ext_getElem (by rw [length_pairing, hmU, hml]) fun k hk hk' => ?_
    rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]
    rw [hml] at hk'
    obtain ⟨hp, he⟩ := hv.word_pairing (hm.symm ▸ (hplace k hk').1)
    rw [hmoved k hk']
    obtain ⟨-, hb, hpb⟩ := hplace _ (hm ▸ hp)
    refine hU.1.pairing_eq (hmU.symm ▸ hb) (hmU.symm ▸ hk') ?_
    rw [hword _ hb, hpb, he, hword k hk']
  have hmoved : ∀ k < m, (movedPairing W.pairing r backwards).getD k 0 =
      if backwards then (r + m - W.pairing.getD ((r + m - k) % m) 0) % m
      else (W.pairing.getD ((k + r) % m) 0 + m - r) % m := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by simp [movedPairing, W.length_pairing, hm, hk])]
    simp [movedPairing, W.length_pairing, hm]
  have hlt : ∀ a, a % m < m := fun a => Nat.mod_lt _ (by omega)
  cases backwards
  · refine main ⟨W.word.rotate r, W.signs⟩ (fun k => (k + r) % m) (fun k => (k + m - r) % m)
      (h.rotate r) rfl (fun k hk => ⟨hlt _, hlt _, ?_⟩) (fun k hk => ?_) hmoved
    · rw [Nat.mod_add_mod, show k + m - r + r = k + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hk]
    · rw [List.getD_eq_getElem _ _ (by simpa [hm] using hk), List.getElem_rotate,
        List.getD_eq_getElem _ _ (hm.symm ▸ hlt _)]
      simp only [hm]
  · have hrev : (⟨W.word.reverse, W.signs⟩ : SignedWord).IsCodeOf K :=
      h.reverse ((W.word.reverse_perm).trans hv) rfl rfl
    refine main ⟨W.word.reverse.rotate (m - 1 - r), W.signs⟩ (fun k => (r + m - k) % m)
      (fun k => (r + m - k) % m) (hrev.rotate _) rfl
      (fun k hk => ⟨hlt _, hlt _, back_back hr hk⟩) (fun k hk => ?_) hmoved
    rw [List.getD_eq_getElem _ _ (by simpa [hm] using hk), List.getElem_rotate,
      List.getElem_reverse, List.getD_eq_getElem _ _ (hm.symm ▸ hlt _)]
    simp only [List.length_reverse, hm]
    congr 1
    rcases le_or_gt k r with hle | hgt
    · rw [Nat.mod_eq_of_lt (a := k + (m - 1 - r)) (by omega),
        show r + m - k = r - k + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show k + (m - 1 - r) = k - r - 1 + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (a := k - r - 1) (by omega),
        Nat.mod_eq_of_lt (a := r + m - k) (by omega)]
      omega

/-- In a least word the pairing is that of a shadow. -/
theorem IsCodeOf.isShadowPairing (h : W.IsCodeOf K) (h₀ : K₀.toSphere.IsotopicB K)
    (hmin : W.size = crossingNumber K₀) :
    IsShadowPairing W.size W.pairing := by
  have hp := h.1.isPairing
  have hnext : ∀ k < 2 * W.size, (k + 1) % (2 * W.size) ≠ W.pairing.getD k 0 := by
    intro k hk he
    rw [← h.1.length_word] at hk he
    refine h.word_succ_div_ne h₀ hmin hk ?_
    rw [he, (h.1.word_pairing hk).2, (mate_spec _).1]
  refine ⟨hp.1, fun k hk => ⟨(hp.2 k hk).1, (hp.2 k hk).2.1,
    h.pairing_parity (h.1.length_word.symm ▸ hk),
    fun he => ?_,
    hnext k hk⟩⟩
  refine hnext _ (hp.2 k hk).1 ?_
  rw [he, (hp.2 k hk).2.1]

/-- **Normal form.** A knot has a least diagram whose word comes from a shadow with a least
pairing. -/
theorem exists_ofShadow_isCodeOf (h₀ : K₀.toSphere.IsotopicB K) (hn : crossingNumber K₀ = n) :
    ∃ p t o, IsShadowPairing n p ∧ IsLeastPairing p ∧ t.length = n ∧ o.length = n ∧
      (ofShadow p t o).IsCodeOf K := by
  let S : Set (List ℕ) := {q | ∃ W : SignedWord, W.IsCodeOf K ∧ W.size = n ∧ W.pairing = q}
  have hfin : S.Finite := by
    refine ((List.finite_length_eq (Fin (2 * n)) (2 * n)).image (·.map Fin.val)).subset ?_
    rintro q ⟨W, hW, rfl, rfl⟩
    have hp := hW.1.isPairing
    refine ⟨List.ofFn fun k : Fin (2 * W.size) => ⟨W.pairing.getD k 0, (hp.2 k k.isLt).1⟩,
      List.length_ofFn, List.ext_getElem (by simp [hp.1]) fun k hk hk' => ?_⟩
    simp only [List.getElem_map, List.getElem_ofFn, List.getD_eq_getElem _ _ hk']
  obtain ⟨W₀, hW₀, hs₀⟩ := exists_isCodeOf h₀
  obtain ⟨p, ⟨W, hW, hs, rfl⟩, hleast⟩ :=
    Set.exists_min_image S id hfin ⟨_, W₀, hW₀, hs₀.trans hn, rfl⟩
  obtain ⟨ht, ho, hi⟩ := hW.1.isIso_ofShadow
  subst hs
  refine ⟨W.pairing, W.senses, _, hW.isShadowPairing h₀ hn.symm, fun r hr => ?_,
    ht, ho, hW.of_isIso (hW.1.isPairing.valid_ofShadow ht ho) hi⟩
  rw [W.length_pairing] at hr
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩ <;>
    · obtain ⟨U, hU, hsU, hpU⟩ := hW.exists_movedPairing hr _
      exact absurd (hleast _ ⟨U, hU, hsU, hpU⟩) (not_le.2 hlt)

end VolumeConjecture.Expansion.SignedWord
