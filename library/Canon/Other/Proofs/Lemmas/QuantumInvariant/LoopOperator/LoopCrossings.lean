import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Arrangement
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Bridge
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.LoopWord
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The crossings of the loop word seen by its strands

With positions reversed the loops are the first positions and the strands of the holes follow in
their order. At each hole the word rises, passes and returns, and leaves every strand where it
was, so the crossings seen by the strands are those of the three sweeps, hole by hole.
-/

noncomputable section

namespace Canon.LoopOperator

/-- The neighbours at a level within a list. -/
theorem pairAt_eq {α : Type*} : ∀ (l : List α) (p : ℕ) (h : p + 1 < l.length),
    pairAt l p = [(l[p], l[p + 1])]
  | x :: y :: l, 0, _ => rfl
  | x :: l, p + 1, h => by
    rw [pairAt, pairAt_eq l p (by simpa using h)]
    rfl

/-- The entries of an exchanged list. -/
theorem getElem?_exchangeAt {α : Type*} : ∀ (l : List α) (p i : ℕ), p + 1 < l.length →
    (exchangeAt l p)[i]? = l[Equiv.swap p (p + 1) i]?
  | x :: y :: l, 0, 0, _ => rfl
  | x :: y :: l, 0, 1, _ => rfl
  | x :: y :: l, 0, i + 2, _ => by
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    rfl
  | x :: l, p + 1, 0, _ => by
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    cases l <;> rfl
  | x :: l, p + 1, i + 1, h => by
    rw [exchangeAt, List.getElem?_cons_succ, getElem?_exchangeAt l p i (by simpa using h),
      show Equiv.swap (p + 1) (p + 1 + 1) (i + 1) = Equiv.swap p (p + 1) i + 1 by
        simp only [Equiv.swap_apply_def]
        split_ifs <;> omega, List.getElem?_cons_succ]

variable {n : ℕ}

/-- An exchange in the list of the values of an arrangement. -/
theorem exchangeAt_ofFn (π : Equiv.Perm (Fin n)) (p : ℕ) (h : p + 1 < n) :
    exchangeAt (List.ofFn π) p = List.ofFn (π * levelSwap n p) := by
  refine List.ext_getElem? fun i => ?_
  rw [getElem?_exchangeAt _ _ _ (by simpa using h)]
  by_cases hi : i < n
  · have hs : Equiv.swap p (p + 1) i < n := by
      simp only [Equiv.swap_apply_def]; split_ifs <;> omega
    simp only [List.getElem?_ofFn, hi, hs, dif_pos, Equiv.Perm.mul_apply, levelSwap, dif_pos h,
      Option.some.injEq]
    refine congrArg π (Fin.ext ?_)
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    simp [hi]

/-- The crossings seen by the strands are those of the list of the strands at the positions. -/
theorem listCrossings_ofFn : ∀ (π : Equiv.Perm (Fin n)) (w : List (ℕ × Bool)),
    (∀ x ∈ w, x.1 + 1 < n) →
      listCrossings (List.ofFn π) w = strandCrossings π w ∧
        listAfter (List.ofFn π) w = List.ofFn (strandsAfter π w)
  | _, [], _ => ⟨rfl, rfl⟩
  | π, (p, o) :: w, hw => by
    have h : p + 1 < n := hw (p, o) (by simp)
    have ih := listCrossings_ofFn (π * levelSwap n p) w fun x hx => hw x (by simp [hx])
    simp only [listCrossings, listAfter, strandCrossings, strandsAfter, h, dif_pos,
      exchangeAt_ofFn π p h, ih,
      pairAt_eq _ p (show p + 1 < (List.ofFn π).length by simpa using h)]
    simp

/-- The list after a word is the image of the one before. -/
theorem listAfter_map {α β : Type*} (f : α → β) : ∀ (l : List α) (w : List (ℕ × Bool)),
    listAfter (l.map f) w = (listAfter l w).map f
  | _, [] => rfl
  | l, (p, o) :: w => by simp [listAfter, exchangeAt_map, listAfter_map f _ w]

variable {g k : ℕ}

/-- The loops passed on the way out of `a`: those further out that stay inside. -/
theorem length_filter_map_succ (P : Fin (k + 1) → Bool) (a : Fin k) :
    (Finset.univ.filter fun b : Fin (k + 1) => a.succ < b ∧ !P b).card =
      (Finset.univ.filter fun b : Fin k => a < b ∧ !P b.succ).card := by
  rw [Fin.card_filter_univ_succ]
  simp

/-- The number of the unchosen after the first. -/
theorem card_filter_zero_lt (P : Fin (k + 1) → Bool) :
    (Finset.univ.filter fun b : Fin (k + 1) => 0 < b ∧ !P b).card =
      ((List.finRange k).filter fun b => !P b.succ).length := by
  rw [Fin.card_filter_univ_succ]
  simp only [lt_irrefl, false_and, if_false, Fin.succ_pos, true_and]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
  congr 1
  ext b
  simp

/-- The rise of a list of loops in terms of their numbers. -/
theorem riseWord_finRange {α : Type*} (inS : α → Bool) (b : ℕ) :
    ∀ {k : ℕ} (f : Fin k → α) (p : ℕ),
      riseWord inS b p ((List.finRange k).map f) =
        ((List.finRange k).filter fun a => inS (f a)).reverse.flatMap fun a : Fin k =>
          moveRight (p + (a : ℕ))
            ((Finset.univ.filter fun c : Fin k => a < c ∧ !inS (f c)).card + b) false
  | 0, f, p => by simp [riseWord]
  | k + 1, f, p => by
    have h := riseWord_finRange inS b (fun a : Fin k => f a.succ) (p + 1)
    rw [List.finRange_succ]
    simp only [List.map_cons, List.map_map, riseWord, List.filter_cons, List.filter_map]
    rw [show ((List.finRange k).map (f ∘ Fin.succ)) = (List.finRange k).map fun a => f a.succ
      from rfl, h]
    simp only [Function.comp_def, List.length_map]
    cases h0 : inS (f 0)
    · simp only [Bool.false_eq_true, if_false, List.append_nil, ← List.map_reverse,
        List.flatMap_map]
      refine List.flatMap_congr fun a _ => ?_
      rw [length_filter_map_succ (fun b => inS (f b)) a, Fin.val_succ]
      congr 1
      omega
    · simp only [if_true, List.reverse_cons, List.flatMap_append, ← List.map_reverse,
        List.flatMap_map, List.flatMap_singleton]
      congr 1
      · refine List.flatMap_congr fun a _ => ?_
        rw [length_filter_map_succ (fun b => inS (f b)) a, Fin.val_succ]
        congr 1
        omega
      · rw [← card_filter_zero_lt fun b => inS (f b)]
        simp

/-- The return of a list of loops in terms of their numbers. -/
theorem returnWord_finRange {α : Type*} (inS : α → Bool) (b : ℕ) :
    ∀ {k : ℕ} (f : Fin k → α) (p : ℕ),
      returnWord inS b p ((List.finRange k).map f) =
        ((List.finRange k).filter fun a => inS (f a)).flatMap fun a : Fin k =>
          moveLeft (p + (a : ℕ) + ((Finset.univ.filter fun c : Fin k => a < c ∧
              !inS (f c)).card + b))
            ((Finset.univ.filter fun c : Fin k => a < c ∧ !inS (f c)).card + b) true
  | 0, f, p => by simp [returnWord]
  | k + 1, f, p => by
    have h := returnWord_finRange inS b (fun a : Fin k => f a.succ) (p + 1)
    rw [List.finRange_succ]
    simp only [List.map_cons, List.map_map, returnWord, List.filter_cons, List.filter_map]
    rw [show ((List.finRange k).map (f ∘ Fin.succ)) = (List.finRange k).map fun a => f a.succ
      from rfl, h]
    simp only [Function.comp_def, List.length_map]
    cases h0 : inS (f 0)
    · simp only [Bool.false_eq_true, if_false, List.nil_append, List.flatMap_map]
      refine List.flatMap_congr fun a _ => ?_
      rw [length_filter_map_succ (fun b => inS (f b)) a, Fin.val_succ]
      congr 1
      omega
    · simp only [if_true, List.flatMap_cons, List.flatMap_map]
      congr 1
      · rw [← card_filter_zero_lt fun b => inS (f b)]
        simp
      · refine List.flatMap_congr fun a _ => ?_
        rw [length_filter_map_succ (fun b => inS (f b)) a, Fin.val_succ]
        congr 1
        omega

/-- A pass as a list of moves to the left. -/
theorem passWord_eq (c : ℕ) : ∀ (h p : ℕ),
    passWord c p h = (List.range h).flatMap fun j => moveLeft (p + j) c true
  | 0, p => by simp [passWord]
  | h + 1, p => by
    rw [passWord, passWord_eq c h (p + 1), List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, Nat.add_zero]
    congr 1
    refine List.flatMap_congr fun j _ => ?_
    congr 1
    omega

variable (S : Fin k → Finset (Fin g)) (m : Fin g → ℕ)

/-- Whether a label is a loop that passes beyond a hole. -/
def passesHole (e : Fin g) : Fin k ⊕ Fin (∑ i, m i) → Bool
  | .inl a => decide (e ∈ S a)
  | .inr _ => false

/-- The labels of the loops. -/
def loopLabels : List (Fin k ⊕ Fin (∑ i, m i)) := (List.finRange k).map Sum.inl

/-- The letters at a hole, with positions reversed, are a passage round the hole. -/
theorem revLevels_holeLevels (e : Fin g) :
    revLevels ((∑ i, m i) + k) (holeLevels S m e) =
      holeWord (passesHole S m e) (loopLabels m) (strandsBefore m e) (m e) := by
  have hN := strandsBefore_add_le m e
  have hc : ∀ a : Fin k, loopsPassed S e a + a + 1 ≤ k := fun a => by
    have h := Finset.card_le_card (s := Finset.univ.filter fun b => a < b ∧ e ∉ S b)
      (t := Finset.Ioi a) fun b hb => Finset.mem_Ioi.2 (Finset.mem_filter.1 hb).2.1
    rw [Fin.card_Ioi] at h
    have := a.isLt
    unfold loopsPassed
    omega
  have hcard : ∀ a : Fin k, (Finset.univ.filter fun c : Fin k =>
      a < c ∧ !passesHole S m e (Sum.inl c)).card = loopsPassed S e a := fun a => by
    simp [loopsPassed, passesHole]
  have hT : (((List.finRange k).map Sum.inl).filter (passesHole S m e)).length =
      (outerLoops S e).length := by
    simp [List.filter_map, outerLoops, passesHole, Function.comp_def]
  have hlen : (outerLoops S e).length ≤ k := by
    simpa [outerLoops] using List.length_filter_le (fun a => decide (e ∈ S a)) (List.finRange k)
  rw [holeWord, loopLabels, riseWord_finRange, returnWord_finRange, passWord_eq, hT]
  simp only [revLevels, holeLevels, List.map_append, List.map_flatMap, hcard, List.length_map,
    List.length_finRange, Nat.zero_add]
  congr 1
  congr 1
  · refine List.flatMap_congr fun a _ => ?_
    rw [riseLevels, moveRight, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have := List.mem_range.1 hx
    have := hc a
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    omega
  · refine List.flatMap_congr fun j hj => ?_
    have := List.mem_range.1 hj
    rw [passLevels, moveLeft, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have := List.mem_range.1 hx
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    omega
  · refine List.flatMap_congr fun a _ => ?_
    rw [returnLevels, moveLeft, List.map_map, Nat.add_assoc (loopsPassed S e a)]
    refine List.ext_getElem (by simp) fun x hx hx' => ?_
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range,
      Function.comp_apply, Prod.mk.injEq, and_true]
    simp only [List.length_map, List.length_range, List.length_reverse] at hx hx'
    have := hc a
    omega

/-- The labels of the positions: loops, then strands. -/
def slotEquiv (N k : ℕ) : Fin (N + k) ≃ Fin k ⊕ Fin N :=
  (finCongr (Nat.add_comm N k)).trans finSumFinEquiv.symm

/-- The list of the labels of the positions. -/
theorem ofFn_slotEquiv (N k : ℕ) :
    List.ofFn (slotEquiv N k) =
      (List.finRange k).map Sum.inl ++ (List.finRange N).map Sum.inr := by
  rw [List.ofFn_congr (Nat.add_comm N k), List.ofFn_add]
  simp only [List.ofFn_eq_map]
  congr 1 <;> refine List.map_congr_left fun x _ => ?_ <;>
    simp [slotEquiv, finSumFinEquiv_symm_apply_natAdd, show ∀ h, Fin.castLE h x = Fin.castAdd N x
      from fun _ => rfl]

/-- The labels of the strands between two numbers. -/
def strandsBetween (lo hi : ℕ) : List (Fin k ⊕ Fin (∑ i, m i)) :=
  (((List.finRange (∑ i, m i)).drop lo).take (hi - lo)).map Sum.inr

/-- The crossings at a hole seen by the strands, in labels. -/
def holeCrossings (e : Fin g) :
    List ((Fin k ⊕ Fin (∑ i, m i)) × (Fin k ⊕ Fin (∑ i, m i)) × Bool) :=
  riseCrossings (passesHole S m e) (strandsBetween m 0 (strandsBefore m e)) (loopLabels m) ++
    (strandsBetween m (strandsBefore m e) (strandsBefore m e + m e)).flatMap
      (fun h => ((loopLabels m).filter (passesHole S m e)).reverse.map fun a => (a, h, true)) ++
    returnCrossings (passesHole S m e)
      (strandsBetween m 0 (strandsBefore m e + m e)) (loopLabels m)

/-- Each hole returns the list to what it was, with its crossings. -/
theorem list_holeLevels (e : Fin g) :
    listCrossings (List.ofFn (slotEquiv (∑ i, m i) k))
        (revLevels ((∑ i, m i) + k) (holeLevels S m e)) = holeCrossings S m e ∧
      listAfter (List.ofFn (slotEquiv (∑ i, m i) k))
        (revLevels ((∑ i, m i) + k) (holeLevels S m e)) =
          List.ofFn (slotEquiv (∑ i, m i) k) := by
  have hN := strandsBefore_add_le m e
  have hBH : strandsBetween (k := k) m 0 (strandsBefore m e) ++
      strandsBetween m (strandsBefore m e) (strandsBefore m e + m e) =
        strandsBetween m 0 (strandsBefore m e + m e) := by
    simp [strandsBetween, ← List.take_add]
  have hl : List.ofFn (slotEquiv (∑ i, m i) k) = loopLabels m ++
      strandsBetween m 0 (strandsBefore m e) ++
      strandsBetween m (strandsBefore m e) (strandsBefore m e + m e) ++
      ((List.finRange (∑ i, m i)).drop (strandsBefore m e + m e)).map Sum.inr := by
    rw [ofFn_slotEquiv, List.append_assoc (loopLabels m), hBH, List.append_assoc, loopLabels]
    simp [strandsBetween]
  have hb : (strandsBetween (k := k) m 0 (strandsBefore m e)).length = strandsBefore m e := by
    simp [strandsBetween]; omega
  have hh : (strandsBetween (k := k) m (strandsBefore m e) (strandsBefore m e + m e)).length =
      m e := by
    simp [strandsBetween]; omega
  have h := list_holeWord (passesHole S m e) (loopLabels m)
    (strandsBetween m 0 (strandsBefore m e))
    (strandsBetween m (strandsBefore m e) (strandsBefore m e + m e))
    (((List.finRange (∑ i, m i)).drop (strandsBefore m e + m e)).map Sum.inr)
  rw [hb, hh, hBH] at h
  rw [revLevels_holeLevels, hl]
  exact h

/-- The crossings of the word seen by the strands, in labels, and the strands after it. -/
theorem strandCrossings_loopLevels :
    (strandCrossings (n := (∑ i, m i) + k) 1 (revLevels ((∑ i, m i) + k) (loopLevels S m))).map
        (fun q => (slotEquiv _ k q.1, slotEquiv _ k q.2.1, q.2.2)) =
      (List.finRange g).flatMap (holeCrossings S m) ∧
    strandsAfter (n := (∑ i, m i) + k) 1 (revLevels ((∑ i, m i) + k) (loopLevels S m)) = 1 := by
  set L := List.ofFn (slotEquiv (∑ i, m i) k)
  have key : ∀ es : List (Fin g),
      listCrossings L (revLevels ((∑ i, m i) + k) (es.flatMap (holeLevels S m))) =
          es.flatMap (holeCrossings S m) ∧
        listAfter L (revLevels ((∑ i, m i) + k) (es.flatMap (holeLevels S m))) = L := by
    intro es
    induction es with
    | nil => simp [revLevels, listCrossings, listAfter]
    | cons e es ih =>
      have h := list_holeLevels S m e
      simp only [revLevels, List.flatMap_cons, List.map_append] at h ih ⊢
      rw [listCrossings_append, listAfter_append, h.1, h.2, ih.1, ih.2]
      exact ⟨rfl, rfl⟩
  have hw : ∀ x ∈ revLevels ((∑ i, m i) + k) (loopLevels S m), x.1 + 1 < (∑ i, m i) + k := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    have := lt_of_mem_loopLevels S m hl
    simp only
    omega
  obtain ⟨h1, h2⟩ := listCrossings_ofFn 1 _ hw
  have hL : L = (List.ofFn (1 : Equiv.Perm (Fin ((∑ i, m i) + k)))).map (slotEquiv _ k) := by
    simp [L, List.map_ofFn]
  obtain ⟨k1, k2⟩ := key (List.finRange g)
  rw [← loopLevels, hL, listCrossings_map, h1] at k1
  rw [← loopLevels, hL, listAfter_map, h2] at k2
  refine ⟨k1, Equiv.ext fun i => ?_⟩
  exact congrFun (List.ofFn_injective
    (List.map_injective_iff.2 (slotEquiv _ k).injective k2)) i

end Canon.LoopOperator
