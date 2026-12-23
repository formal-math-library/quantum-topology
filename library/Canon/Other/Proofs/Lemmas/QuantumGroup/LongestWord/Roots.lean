import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.WordRoots
import Canon.Other.Proofs.QuantumGroup.PivotalElement
import Mathlib.Data.Set.Card

/-!
# Reduced words and positive roots

In finite type the roots of a reduced word are distinct positive roots, so a reduced word has at
most as many letters as there are positive roots. The words of that length are the words of the
longest element, and their roots are all the positive roots.

## Main statements

* `Canon.CartanDatum.IsReducedWord.length_le_ncard_positiveRoots`
* `Canon.CartanDatum.IsLongestWord.range_wordRoot`
* `Canon.CartanDatum.IsFiniteType.isLongestWord_iff`
-/

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- In finite type the roots of a reduced word are positive roots. -/
lemma IsReducedWord.wordRoot_mem_positiveRoots {w : List I} (h : D.IsReducedWord w)
    (hD : D.IsFiniteType) (r : Fin w.length) : D.wordRoot w r ∈ D.positiveRoots :=
  ⟨⟨_, D.wordProd_mem_weylGroup _, _, rfl⟩, h.wordRoot_nonneg hD r⟩

/-- In finite type the roots of a reduced word are distinct. -/
lemma IsReducedWord.wordRoot_injective : ∀ {w : List I}, D.IsReducedWord w → D.IsFiniteType →
    Function.Injective (D.wordRoot w) := by
  intro w
  induction w with
  | nil => exact fun _ _ r => r.elim0
  | cons i w ih =>
    intro h hD
    have key : ∀ r, D.simpleReflection i (D.wordRoot w r) ≠ single i 1 := fun r e => by
      have e' := congrArg (D.simpleReflection i) e
      rw [← LinearEquiv.mul_apply, simpleReflection_mul_self, simpleReflection_single_self] at e'
      have h0 := h.of_cons.wordRoot_nonneg hD r i
      rw [show D.wordRoot w r = -single i 1 from e'] at h0
      simp at h0
    intro r s e
    induction r using Fin.cases with
    | zero =>
      induction s using Fin.cases with
      | zero => rfl
      | succ s =>
        rw [wordRoot_cons_succ] at e
        exact absurd (e.symm.trans (wordRoot_cons_zero i w)) (key s)
    | succ r =>
      induction s using Fin.cases with
      | zero =>
        rw [wordRoot_cons_succ] at e
        exact absurd (e.trans (wordRoot_cons_zero i w)) (key r)
      | succ s =>
        rw [wordRoot_cons_succ, wordRoot_cons_succ] at e
        exact congrArg Fin.succ (ih h.of_cons hD ((D.simpleReflection i).injective e))

/-- In finite type a reduced word has at most as many letters as there are positive roots. -/
lemma IsReducedWord.length_le_ncard_positiveRoots {w : List I} (h : D.IsReducedWord w)
    (hD : D.IsFiniteType) : w.length ≤ D.positiveRoots.ncard := by
  have h' := Set.ncard_le_ncard (Set.range_subset_iff.2 (h.wordRoot_mem_positiveRoots hD))
    hD.finite_positiveRoots
  rwa [Set.ncard_range_of_injective (h.wordRoot_injective hD), Nat.card_fin] at h'

/-- A positive root that the inverse of a word makes negative is a root of that word. -/
lemma IsFiniteType.exists_wordRoot_eq_of_nonpos (hD : D.IsFiniteType) {β : I →₀ ℤ}
    (hβ : β ∈ D.positiveRoots) :
    ∀ w : List I, D.wordProd w.reverse β ≤ 0 → ∃ r, D.wordRoot w r = β := by
  obtain ⟨⟨g, hg, j, rfl⟩, hpos⟩ := hβ
  have hne : g (single j 1) ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 (single_ne_zero.2 one_ne_zero)
  intro w
  induction w using List.reverseRecOn with
  | nil => intro h; exact absurd (le_antisymm (by simpa using h) hpos) hne
  | append_singleton u i ih =>
    intro h
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, wordProd_cons] at h
    have hmem := mul_mem (D.wordProd_mem_weylGroup u.reverse) hg
    rcases hD.nonneg_or_nonpos hmem j with hp | hn
    · have e : D.wordProd u.reverse (g (single j 1)) = single i 1 :=
        hD.eq_single_of_reflection_nonpos hmem hp h
      refine ⟨⟨u.length, by simp⟩, ?_⟩
      have e' : D.wordProd u (D.wordProd u.reverse (g (single j 1))) = g (single j 1) := by
        have := D.wordProd_reverse_mul u.reverse
        rw [List.reverse_reverse] at this
        exact LinearEquiv.congr_fun this _
      rw [e] at e'
      simpa [wordRoot] using e'
    · obtain ⟨r, hr⟩ := ih hn
      refine ⟨⟨r, by simp⟩, ?_⟩
      rw [← hr]
      simp only [wordRoot, List.get_eq_getElem, List.take_append_of_le_length r.2.le,
        List.getElem_append_left r.2]

/-- The roots of a word of the longest element are all the positive roots. -/
lemma IsLongestWord.range_wordRoot {w : List I} (h : D.IsLongestWord w) (hD : D.IsFiniteType) :
    Set.range (D.wordRoot w) = D.positiveRoots := by
  refine Set.Subset.antisymm
    (Set.range_subset_iff.2 (h.1.wordRoot_mem_positiveRoots hD)) fun β hβ => ?_
  have hpos := hβ.2
  obtain ⟨g, hg, j, rfl⟩ := hβ.1
  refine hD.exists_wordRoot_eq_of_nonpos hβ w ?_
  rcases hD.nonneg_or_nonpos (mul_mem (D.wordProd_mem_weylGroup w.reverse) hg) j with hp | hn
  · have hle : ∀ x : I →₀ ℤ, 0 ≤ x → D.wordProd w x ≤ 0 := fun x hx => by
      conv_lhs => rw [← x.sum_single]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_nonpos fun l _ => ?_
      rw [show single l (x l) = x l • single l (1 : ℤ) by simp, map_smul]
      exact smul_nonpos_of_nonneg_of_nonpos (hx l) (h.2 l)
    have e := hle _ hp
    have hinv := D.wordProd_reverse_mul w.reverse
    rw [List.reverse_reverse] at hinv
    rw [show D.wordProd w ((D.wordProd w.reverse * g) (single j 1)) = g (single j 1) from
      LinearEquiv.congr_fun hinv _] at e
    exact absurd (le_antisymm e hpos)
      ((LinearEquiv.map_ne_zero_iff _).2 (single_ne_zero.2 one_ne_zero))
  · exact hn

/-- A word of the longest element has as many letters as there are positive roots. -/
lemma IsLongestWord.length_eq {w : List I} (h : D.IsLongestWord w) (hD : D.IsFiniteType) :
    w.length = D.positiveRoots.ncard := by
  rw [← h.range_wordRoot hD, Set.ncard_range_of_injective (h.1.wordRoot_injective hD),
    Nat.card_fin]

/-- A reduced word that cannot be extended on the right is a word of the longest element. -/
lemma IsFiniteType.isLongestWord_of_forall_not_isReducedWord (hD : D.IsFiniteType) {w : List I}
    (h : D.IsReducedWord w) (hmax : ∀ i, ¬ D.IsReducedWord (w ++ [i])) : D.IsLongestWord w := by
  refine ⟨h, fun i => ?_⟩
  rcases hD.nonneg_or_nonpos (D.wordProd_mem_weylGroup w) i with hp | hn
  · refine absurd (fun v hv => ?_) (hmax i)
    rw [wordProd_append, wordProd_cons, wordProd_nil, mul_one] at hv
    by_contra hlt
    simp only [List.length_append, List.length_singleton, not_le] at hlt
    have hneg : D.wordProd v (single i 1) ≤ 0 := by
      rw [hv, LinearEquiv.mul_apply, simpleReflection_single_self, map_neg, neg_nonpos]
      exact hp
    obtain ⟨v', hlen, he⟩ := hD.exists_exchange i v hneg
    have := h v' (mul_right_cancel (he.symm.trans hv))
    omega
  · exact hn

/-- In finite type the words of the longest element are the reduced words with as many letters as
there are positive roots. -/
lemma IsFiniteType.isLongestWord_iff (hD : D.IsFiniteType) {w : List I} :
    D.IsLongestWord w ↔ D.IsReducedWord w ∧ w.length = D.positiveRoots.ncard := by
  refine ⟨fun h => ⟨h.1, h.length_eq hD⟩, fun ⟨h, hlen⟩ =>
    hD.isLongestWord_of_forall_not_isReducedWord h fun i hi => ?_⟩
  have := hi.length_le_ncard_positiveRoots hD
  simp only [List.length_append, List.length_singleton] at this
  omega

end Canon.CartanDatum
