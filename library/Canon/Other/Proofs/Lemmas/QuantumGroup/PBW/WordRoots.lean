import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylGroupFiniteType
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The roots of a reduced word

In finite type the roots attached to a reduced word are positive. A simple root that can be put in
front of a reduced word is none of its roots, and every simple root is a root of a word of the
longest element.
-/

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I}

lemma wordProd_append (u v : List I) : D.wordProd (u ++ v) = D.wordProd u * D.wordProd v := by
  simp [wordProd]

/-- A subword at the end of a reduced word is reduced. -/
lemma IsReducedWord.of_cons {i : I} {w : List I} (h : D.IsReducedWord (i :: w)) :
    D.IsReducedWord w := fun v hv => by
  have := h (i :: v) (by rw [wordProd_cons, wordProd_cons, hv])
  simpa using this

@[simp] lemma wordRoot_cons_zero (i : I) (w : List I) :
    D.wordRoot (i :: w) ⟨0, by simp⟩ = single i 1 := by simp [wordRoot]

@[simp] lemma wordRoot_cons_succ (i : I) (w : List I) (r : Fin w.length) :
    D.wordRoot (i :: w) r.succ = D.simpleReflection i (D.wordRoot w r) := by
  simp [wordRoot]

/-- In finite type the roots of a reduced word are positive. -/
lemma IsReducedWord.wordRoot_nonneg {w : List I} (h : D.IsReducedWord w) (hD : D.IsFiniteType)
    (r : Fin w.length) : 0 ≤ D.wordRoot w r := by
  rcases hD.nonneg_or_nonpos (D.wordProd_mem_weylGroup (w.take r)) (w.get r) with hp | hn
  · exact hp
  obtain ⟨v, hlen, hv⟩ := hD.exists_exchange (w.get r) (w.take r) hn
  have e : D.wordProd (v ++ w.drop (r + 1)) = D.wordProd w := by
    conv_rhs => rw [← List.take_append_drop r w, List.drop_eq_getElem_cons r.2]
    rw [wordProd_append, wordProd_append, wordProd_cons, hv, mul_assoc, List.get_eq_getElem,
      ← mul_assoc (D.simpleReflection _), simpleReflection_mul_self, one_mul]
  have := h _ e
  simp only [List.length_append, List.length_drop, List.length_take] at this hlen
  omega

lemma wordRoot_ne_zero (w : List I) (r : Fin w.length) : D.wordRoot w r ≠ 0 :=
  (LinearEquiv.map_ne_zero_iff _).2 (single_ne_zero.2 one_ne_zero)

/-- A simple root that can be put in front of a reduced word is none of its roots. -/
lemma IsReducedWord.wordRoot_ne_single {i : I} {w : List I} (h : D.IsReducedWord (i :: w))
    (hD : D.IsFiniteType) (r : Fin w.length) : D.wordRoot w r ≠ single i 1 := fun e => by
  have := h.wordRoot_nonneg hD r.succ
  rw [wordRoot_cons_succ, e, simpleReflection_single_self] at this
  simpa using this i

/-- A combination with natural coefficients of the roots of a reduced word that is the simple root
`α i` contains that root. -/
lemma IsReducedWord.exists_wordRoot_eq_single {w : List I} (h : D.IsReducedWord w)
    (hD : D.IsFiniteType) {i : I} {m : Fin w.length → ℕ}
    (hm : ∑ r, m r • D.wordRoot w r = single i 1) : ∃ r, D.wordRoot w r = single i 1 := by
  obtain ⟨r, hr⟩ : ∃ r, m r ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    simp [hc, eq_comm, single_eq_zero] at hm
  refine ⟨r, ?_⟩
  have hle : D.wordRoot w r ≤ single i 1 := by
    rw [← hm]
    refine le_trans ?_ (Finset.single_le_sum (fun s _ => nsmul_nonneg (h.wordRoot_nonneg hD s) _)
      (Finset.mem_univ r))
    calc D.wordRoot w r = 1 • D.wordRoot w r := (one_nsmul _).symm
      _ ≤ m r • D.wordRoot w r :=
        nsmul_le_nsmul_left (h.wordRoot_nonneg hD r) (Nat.one_le_iff_ne_zero.2 hr)
  ext j
  have h1 := hle j
  have h0 := h.wordRoot_nonneg hD r j
  rcases eq_or_ne i j with rfl | hij
  · simp only [single_eq_same, coe_zero, Pi.zero_apply] at h1 h0 ⊢
    rcases h0.lt_or_eq with hpos | hzero
    · omega
    · refine absurd ?_ (wordRoot_ne_zero (D := D) w r)
      ext l
      rcases eq_or_ne i l with rfl | hil
      · exact hzero.symm
      · exact le_antisymm (by simpa [single_eq_of_ne (Ne.symm hil)] using hle l)
          (h.wordRoot_nonneg hD r l)
  · simp only [single_eq_of_ne (Ne.symm hij), coe_zero, Pi.zero_apply] at h1 h0 ⊢
    omega

/-- A simple root sent to a negative root by the inverse of a word is a root of that word. -/
lemma IsFiniteType.exists_wordRoot_eq (hD : D.IsFiniteType) {l : I} :
    ∀ w : List I, D.wordProd w.reverse (single l 1) ≤ 0 →
      ∃ r, D.wordRoot w r = single l 1 := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro h; exact absurd (h l) (by simp)
  | append_singleton u i ih =>
    intro h
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, wordProd_cons] at h
    have hmem := D.wordProd_mem_weylGroup u.reverse
    rcases hD.nonneg_or_nonpos hmem l with hp | hn
    · have e : D.wordProd u.reverse (single l 1) = single i 1 :=
        hD.eq_single_of_reflection_nonpos hmem hp (by simpa using h)
      refine ⟨⟨u.length, by simp⟩, ?_⟩
      have e' : D.wordProd u (D.wordProd u.reverse (single l 1)) = single l 1 := by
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

/-- The reverse of a reduced word is reduced. -/
lemma IsReducedWord.reverse {w : List I} (h : D.IsReducedWord w) : D.IsReducedWord w.reverse := by
  intro v hv
  have key := h v.reverse ((eq_inv_of_mul_eq_one_left (D.wordProd_reverse_mul v)).trans
    (by rw [hv, ← eq_inv_of_mul_eq_one_left (D.wordProd_reverse_mul w.reverse),
      List.reverse_reverse]))
  simpa using key

/-- The inverse of a word of the longest element sends simple roots to negative roots. -/
lemma IsLongestWord.wordProd_reverse_nonpos {w : List I} (h : D.IsLongestWord w)
    (hD : D.IsFiniteType) (l : I) : D.wordProd w.reverse (single l 1) ≤ 0 := by
  rcases hD.nonneg_or_nonpos (D.wordProd_mem_weylGroup w.reverse) l with hp | hn
  · refine absurd ?_ (not_le.2 (zero_lt_one' ℤ))
    have e : D.wordProd w (D.wordProd w.reverse (single l 1)) = single l 1 := by
      have := D.wordProd_reverse_mul w.reverse
      rw [List.reverse_reverse] at this
      exact LinearEquiv.congr_fun this _
    have hle : ∀ x : I →₀ ℤ, 0 ≤ x → D.wordProd w x ≤ 0 := fun x hx => by
      conv_lhs => rw [← x.sum_single]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_nonpos fun j _ => ?_
      rw [show single j (x j) = x j • single j (1 : ℤ) by simp, map_smul]
      exact smul_nonpos_of_nonneg_of_nonpos (hx j) (h.2 j)
    have := hle _ hp l
    rw [e] at this
    simp at this
  · exact hn

/-- Every simple root is a root of a word of the longest element. -/
lemma IsLongestWord.exists_wordRoot_eq {w : List I} (h : D.IsLongestWord w) (hD : D.IsFiniteType)
    (l : I) : ∃ r, D.wordRoot w r = single l 1 :=
  hD.exists_wordRoot_eq w (h.wordProd_reverse_nonpos hD l)

/-- The inverse of a word of the longest element permutes the simple roots up to sign. -/
lemma IsLongestWord.exists_wordProd_reverse_eq_neg {w : List I} (h : D.IsLongestWord w)
    (hD : D.IsFiniteType) (j : I) :
    ∃ l, D.wordProd w.reverse (single j 1) = -single l 1 := by
  classical
  set x := -D.wordProd w.reverse (single j 1) with hx
  have hx0 : 0 ≤ x := neg_nonneg.2 (h.wordProd_reverse_nonpos hD j)
  have hcancel : D.wordProd w (D.wordProd w.reverse (single j 1)) = single j 1 := by
    have := D.wordProd_reverse_mul w.reverse
    rw [List.reverse_reverse] at this
    exact LinearEquiv.congr_fun this _
  have hle : ∀ z : I →₀ ℤ, 0 ≤ z → D.wordProd w z ≤ 0 := fun z hz => by
    conv_lhs => rw [← z.sum_single]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_nonpos fun m _ => ?_
    rw [show single m (z m) = z m • single m (1 : ℤ) by simp, map_smul]
    exact smul_nonpos_of_nonneg_of_nonpos (hz m) (h.2 m)
  obtain ⟨l, hl⟩ : ∃ l, 0 < x l := by
    by_contra hc
    refine (single_ne_zero.2 one_ne_zero : single j (1 : ℤ) ≠ 0) ?_
    have : x = 0 := le_antisymm (fun m => not_lt.1 fun hm => hc ⟨m, hm⟩) hx0
    rw [← hcancel, show D.wordProd w.reverse (single j 1) = 0 from neg_eq_zero.1 this, map_zero]
  have hy : 0 ≤ x - single l 1 := fun m => by
    rcases eq_or_ne l m with rfl | hm
    · simp; omega
    · simpa [single_eq_of_ne (Ne.symm hm)] using hx0 m
  have hsum : D.wordProd w (single l 1) + D.wordProd w (x - single l 1) = -single j 1 := by
    rw [← map_add, add_sub_cancel, hx, map_neg, hcancel]
  have hbound : ∀ m, (-single j (1 : ℤ) : I →₀ ℤ) m ≤ D.wordProd w (single l 1) m := fun m => by
    rw [← hsum, Finsupp.add_apply]
    have h2 := hle _ hy m
    simp only [coe_zero, Pi.zero_apply] at h2
    omega
  have hzero : ∀ m, j ≠ m → D.wordProd w (single l 1) m = 0 := fun m hm =>
    le_antisymm (h.2 l m) (by simpa [single_eq_of_ne (Ne.symm hm)] using hbound m)
  have hj : D.wordProd w (single l 1) j ≠ 0 := fun h0 =>
    (single_ne_zero.2 one_ne_zero : single l (1 : ℤ) ≠ 0) ((D.wordProd w).map_eq_zero_iff.1
      (Finsupp.ext fun m => by rcases eq_or_ne j m with rfl | hm; exacts [h0, hzero m hm]))
  have hl' : D.wordProd w (single l 1) = -single j 1 := by
    ext m
    rcases eq_or_ne j m with rfl | hm
    · have h1 := h.2 l j
      have h3 := hbound j
      simp only [Finsupp.neg_apply, single_eq_same, coe_zero, Pi.zero_apply] at h1 h3 ⊢
      omega
    · simp [hzero m hm, single_eq_of_ne (Ne.symm hm)]
  refine ⟨l, (D.wordProd w).injective ?_⟩
  rw [hcancel, map_neg, hl', neg_neg]

end Canon.CartanDatum
