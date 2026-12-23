import Canon.Other.Proofs.Lemmas.Knot.GaussMovesLift
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Gauss
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Moves
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Planar
import Mathlib.Data.List.GetD
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Checked moves of words are moves of Gauss diagrams

The Gauss diagram of a valid word follows the word on the natural numbers, so every witness that
the checker accepts is a move between the Gauss diagrams of the two words.

* `VolumeConjecture.Expansion.SignedWord.exists_return_filter`: dropping entries of a cycle.
* `VolumeConjecture.Expansion.SignedWord.virtualStep_of_move?`: an accepted witness is a move.
-/

namespace VolumeConjecture.Expansion.SignedWord

open Function

/-- In a list without repeats, the entries of which not all are kept, the successor among the kept
entries is the first return of the successor among all entries. -/
theorem exists_return_filter {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {p : α → Bool} {x : α} (hx : x ∈ l) (hp : p x = true) :
    ∃ k : ℕ, 0 < k ∧ l.formPerm^[k] x = (l.filter p).formPerm x ∧
      ∀ j : ℕ, 0 < j → j < k → p (l.formPerm^[j] x) = false := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
  have hr : (a ++ x :: b) ~r (x :: (b ++ a)) := by
    simpa using (List.isRotated_append (l := a) (l' := x :: b))
  have hl' : (x :: (b ++ a)).Nodup := hr.nodup_iff.1 hl
  have hrf : (a ++ x :: b).filter p ~r x :: (b ++ a).filter p := by
    rw [List.filter_append, List.filter_cons_of_pos hp, List.filter_append]
    simpa using (List.isRotated_append (l := a.filter p) (l' := x :: b.filter p))
  rw [List.formPerm_eq_of_isRotated hl hr, List.formPerm_eq_of_isRotated (hl.filter p) hrf]
  generalize hc : b ++ a = tl at hl'
  have hit : ∀ j (hj : j < (x :: tl).length), (x :: tl).formPerm^[j] x = (x :: tl)[j] := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply', ih (by omega), List.formPerm_apply_getElem _ hl']
      congr 1
      exact Nat.mod_eq_of_lt hj
  rcases hq : tl.filter p with _ | ⟨y, r⟩
  · refine ⟨tl.length + 1, by omega, ?_, fun j hj hj' => ?_⟩
    · rw [iterate_succ_apply', hit _ (by simp), List.formPerm_apply_getElem _ hl']
      simp
    · rw [hit j (by simpa using hj')]
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      have h := List.filter_eq_nil_iff.1 hq (tl[i]'(by simp at hj'; omega)) (List.getElem_mem _)
      simpa using h
  · obtain ⟨pre, post, rfl, hpre, hy, -⟩ := List.filter_eq_cons_iff.1 hq
    refine ⟨pre.length + 1, by omega, ?_, fun j hj hj' => ?_⟩
    · rw [hit _ (by simp), List.formPerm_apply_head x y _ ?_]
      · simp
      · have h := hl'.filter p
        rwa [List.filter_cons_of_pos hp, hq] at h
    · rw [hit j (by simp; omega)]
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      have h := hpre (pre[i]'(by omega)) (List.getElem_mem _)
      simp only [List.getElem_cons_succ]
      rw [List.getElem_append_left (by omega : i < pre.length)]
      simpa using h

/-- The cycle of a list carried along by a map that is injective on it. -/
theorem formPerm_map_apply {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β} {l : List α}
    (hl : l.Nodup) (hf : (l.map f).Nodup) {x : α} (hx : x ∈ l) :
    (l.map f).formPerm (f x) = f (l.formPerm x) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have h1 := List.formPerm_apply_getElem _ hf i (by simpa using hi)
  rw [List.formPerm_apply_getElem _ hl i hi]
  simpa using h1

/-- The visit of a number below twice the number of crossings. -/
theorem exists_visitCode_eq {n x : ℕ} (hx : x < 2 * n) :
    ∃ v : Fin n × Bool, visitCode v = x := by
  refine ⟨(⟨x / 2, by omega⟩, x % 2 == 1), ?_⟩
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [visitCode, h] <;> omega

/-- The crossing of a visit is half of its number. -/
theorem visitCode_div_two {n : ℕ} (v : Fin n × Bool) : visitCode v / 2 = v.1 := by
  obtain ⟨a, b⟩ := v
  cases b <;> simp [visitCode]
  omega

/-- The parity of the number of a visit tells the upper strand. -/
theorem visitCode_mod_two {n : ℕ} (v : Fin n × Bool) :
    visitCode v % 2 = if v.2 = true then 1 else 0 := by
  obtain ⟨a, b⟩ := v
  cases b <;> simp [visitCode]

variable {W : SignedWord}

/-- A valid word holds the numbers of all visits and no others. -/
theorem Valid.mem_word_iff (h : W.Valid) {x : ℕ} : x ∈ W.word ↔ x < 2 * W.size :=
  (List.Perm.mem_iff h).trans List.mem_range

/-- A valid word has no visit twice. -/
theorem Valid.visits_nodup (h : W.Valid) : W.visits.Nodup :=
  List.Nodup.of_map visitCode (h.map_visits.symm ▸ h.nodup)

/-- The Gauss diagram of a valid word goes on as the word does. -/
theorem Valid.visitCode_next (h : W.Valid) (v : Fin W.size × Bool) :
    visitCode (W.gauss.next v) = W.word.formPerm (visitCode v) := by
  conv_rhs => rw [← h.map_visits]
  exact (formPerm_map_apply h.visits_nodup (h.map_visits.symm ▸ h.nodup) (h.mem_visits v)).symm

/-- Several steps of the Gauss diagram are several steps of the word. -/
theorem Valid.visitCode_iterate (h : W.Valid) (v : Fin W.gauss.numArrows × Bool) (k : ℕ) :
    visitCode (W.gauss.next^[k] v) = W.word.formPerm^[k] (visitCode v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact (h.visitCode_next _).trans (congrArg _ ih)

/-- The successor read in a valid word is that of its cycle. -/
theorem Valid.nextVisit_eq (h : W.Valid) {x : ℕ} (hx : x ∈ W.word) :
    W.nextVisit x = W.word.formPerm x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.formPerm_apply_getElem _ h.nodup i hi, nextVisit, h.nodup.idxOf_getElem i hi,
    List.getD_eq_getElem]

/-- The successor read in a valid word is that of its Gauss diagram. -/
theorem Valid.nextVisit_visitCode (h : W.Valid) (v : Fin W.size × Bool) :
    W.nextVisit (visitCode v) = visitCode (W.gauss.next v) := by
  rw [h.nextVisit_eq (h.visitCode_mem v), h.visitCode_next]

/-- A comparison of successors in a word is one in its Gauss diagram. -/
theorem Valid.next_eq_iff (h : W.Valid) {v w : Fin W.size × Bool} :
    W.nextVisit (visitCode v) = visitCode w ↔ W.gauss.next v = w := by
  rw [h.nextVisit_visitCode]
  exact visitCode_injective.eq_iff

/-- The Gauss diagram of a valid word has one circle. -/
theorem Valid.numCircles_gauss (h : W.Valid) : W.gauss.numCircles = 1 := by
  rw [Canon.GaussDiagram.numCircles_eq_numCircleOrbits, Canon.numCircleOrbits]
  rcases Nat.eq_zero_or_pos W.size with h0 | h0
  · have : IsEmpty (Fin W.gauss.numArrows × Bool) := ⟨fun v => by
      have := v.1.isLt
      simp only [gauss] at this
      omega⟩
    rw [Nat.card_eq_zero.2 (Or.inl ⟨fun q => Quotient.inductionOn q isEmptyElim⟩)]
    simp [h0]
  · have hne : W.gauss.numEmptyCircles = 0 := if_neg h0.ne'
    have : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid W.gauss.next)) = 1 := by
      refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun q q' => ?_⟩, ⟨Quotient.mk _ (⟨0, h0⟩, true)⟩⟩
      refine Quotient.inductionOn₂ q q' fun v w => Quotient.sound ?_
      by_cases e : v = w
      · subst e; exact Equiv.Perm.SameCycle.refl _ _
      have hlen : 2 ≤ W.visits.length := by
        rw [← List.length_map visitCode, h.map_visits, h.length_eq, List.length_range]
        omega
      exact (List.isCycle_formPerm h.visits_nodup hlen).sameCycle
        ((List.formPerm_apply_mem_ne_self_iff _ h.visits_nodup _ (h.mem_visits v)).2 hlen)
        ((List.formPerm_apply_mem_ne_self_iff _ h.visits_nodup _ (h.mem_visits w)).2 hlen)
    rw [this, hne]

/-- Keeping and renumbering some crossings is an erasure of the others. -/
theorem exists_erasure_renumber (h : W.Valid) {ord : List ℕ} (hnd : ord.Nodup)
    (hlt : ∀ c ∈ ord, c < W.size) (hV : (W.renumber ord).Valid)
    {S : Finset (Fin W.size)} (hS : ∀ a : Fin W.size, a ∈ S ↔ (a : ℕ) ∉ ord) :
    W.gauss.IsErasure (W.renumber ord).gauss S := by
  refine ⟨hV.numCircles_gauss.trans h.numCircles_gauss.symm, ?_⟩
  have hlen : (W.renumber ord).size = ord.length := List.length_map _
  have hlen' : (W.renumber ord).gauss.numArrows = ord.length := hlen
  let e : Fin (W.renumber ord).size ↪ Fin W.size :=
    ⟨fun a => ⟨ord[(a : ℕ)]'(by omega), hlt _ (List.getElem_mem _)⟩, fun a b hab =>
      Fin.ext ((hnd.getElem_inj_iff).1 (congrArg Fin.val hab))⟩
  refine ⟨e, fun a => ?_, fun a => ?_, fun v => ?_⟩
  · refine Iff.trans ?_ ((List.mem_iff_getElem (a := ((a : Fin W.size) : ℕ)) (l := ord)).symm.trans
      (not_iff_not.2 (hS a) |>.trans not_not).symm)
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, by omega, rfl⟩
    · rintro ⟨i, hi, hi'⟩
      exact ⟨⟨i, by omega⟩, Fin.ext hi'⟩
  · show ((W.renumber ord).signs[(a : Fin _)]) = W.signs[e a]
    show (ord.map fun c => W.signs.getD c false)[(a : ℕ)]'(by simp; omega) = _
    rw [List.getElem_map]
    exact List.getD_eq_getElem _ _ (hlt _ (List.getElem_mem _))
  · set p : ℕ → Bool := fun x => ord.contains (x / 2) with hp
    set f : ℕ → ℕ := fun x => 2 * ord.idxOf (x / 2) + x % 2 with hf
    have hcode : ∀ w, f (visitCode (Prod.map e id w)) = visitCode w ∧
        p (visitCode (Prod.map e id w)) = true := fun w => by
      refine ⟨?_, ?_⟩
      · rw [hf]
        simp only [visitCode_div_two, visitCode_mod_two]
        show 2 * ord.idxOf ord[(w.1 : ℕ)] + _ = _
        rw [hnd.idxOf_getElem]
        rfl
      · simp only [hp, visitCode_div_two, List.contains_iff_mem]
        exact List.getElem_mem _
    have hword : (W.renumber ord).word = (W.word.filter p).map f := rfl
    have hmem : visitCode (Prod.map e id v) ∈ W.word.filter p :=
      List.mem_filter.2 ⟨h.visitCode_mem _, (hcode v).2⟩
    obtain ⟨k, hk, hk1, hk2⟩ := exists_return_filter h.nodup (h.visitCode_mem _) (hcode v).2
    obtain ⟨w, hw⟩ : ∃ w, visitCode (Prod.map e id w) =
        (W.word.filter p).formPerm (visitCode (Prod.map e id v)) := by
      set y := (W.word.filter p).formPerm (visitCode (Prod.map e id v))
      have hy : y ∈ W.word.filter p := List.formPerm_apply_mem_of_mem hmem
      obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
      obtain ⟨⟨c, b⟩, hcb⟩ := exists_visitCode_eq (h.mem_word_iff.1 hy1)
      rw [← hcb] at hy2
      simp only [hp, visitCode_div_two, List.contains_iff_mem, List.mem_iff_getElem] at hy2
      obtain ⟨i, hi, hi'⟩ := hy2
      exact ⟨(⟨i, by omega⟩, b), (congrArg (2 * · + (if b = true then 1 else 0)) hi').trans hcb⟩
    have hnext : (W.renumber ord).gauss.next v = w := by
      refine visitCode_injective ((hV.visitCode_next v).trans ?_)
      rw [hword]
      refine (congrArg _ (hcode v).1.symm).trans ?_
      rw [formPerm_map_apply (h.nodup.filter p) (hword ▸ hV.nodup) hmem, ← hw]
      exact (hcode w).1
    refine ⟨k, hk, visitCode_injective ((h.visitCode_iterate _ k).trans (hk1.trans ?_)),
      fun j hj hjk => ?_⟩
    · rw [hnext]
      exact hw.symm
    · refine (hS _).2 fun hmem' => Bool.false_ne_true ((hk2 j hj hjk).symm.trans ?_)
      refine (congrArg p (h.visitCode_iterate _ j)).symm.trans ?_
      exact (congrArg ord.contains (visitCode_div_two _)).trans (List.contains_iff_mem.2 hmem')

/-- Taking crossings away is an erasure. -/
theorem exists_erasure_erase (h : W.Valid) {cs : List ℕ} (hV : (W.erase cs).Valid)
    {S : Finset (Fin W.size)} (hS : ∀ a : Fin W.size, a ∈ S ↔ (a : ℕ) ∈ cs) :
    W.gauss.IsErasure (W.erase cs).gauss S :=
  exists_erasure_renumber h (List.nodup_range.filter _)
    (fun c hc => List.mem_range.1 (List.mem_filter.1 hc).1) hV fun a => by
      simp [hS]

/-- The first move at a crossing. -/
theorem isFirstMove_of_isLoopAt (h : W.Valid) {c : ℕ} (hc : W.isLoopAt c)
    (hV : (W.erase [c]).Valid) : W.gauss.IsFirstMove (W.erase [c]).gauss := by
  simp only [isLoopAt, Bool.and_eq_true, decide_eq_true_eq, adjacentVisits, Bool.or_eq_true,
    beq_iff_eq] at hc
  obtain ⟨hlt, hadj⟩ := hc
  have hS : W.gauss.IsErasure (W.erase [c]).gauss {(⟨c, hlt⟩ : Fin W.size)} :=
    exists_erasure_erase h hV fun a =>
      Finset.mem_singleton.trans (Fin.ext_iff.trans List.mem_singleton.symm)
  rcases hadj with e | e
  · exact ⟨⟨c, hlt⟩, false,
      (h.next_eq_iff (v := (⟨c, hlt⟩, false)) (w := (⟨c, hlt⟩, true))).1 (by simpa [visitCode]), hS⟩
  · exact ⟨⟨c, hlt⟩, true,
      (h.next_eq_iff (v := (⟨c, hlt⟩, true)) (w := (⟨c, hlt⟩, false))).1 (by simpa [visitCode]), hS⟩

/-- The second move at two crossings. -/
theorem isSecondMove_of_isBigonAt (h : W.Valid) {c d : ℕ} (hcd : W.isBigonAt c d)
    (hV : (W.erase [c, d]).Valid) : W.gauss.IsSecondMove (W.erase [c, d]).gauss := by
  simp only [isBigonAt, Bool.and_eq_true, decide_eq_true_eq, adjacentVisits, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne] at hcd
  obtain ⟨⟨⟨⟨hc, hd, hne⟩, hs⟩, hu⟩, hl⟩ := hcd
  have hS : W.gauss.IsErasure (W.erase [c, d]).gauss
      ({⟨c, hc⟩, ⟨d, hd⟩} : Finset (Fin W.size)) :=
    exists_erasure_erase h hV fun a => by
      refine Finset.mem_insert.trans ?_
      rw [List.mem_pair, Fin.ext_iff]
      exact or_congr_right (Finset.mem_singleton.trans Fin.ext_iff)
  refine ⟨⟨c, hc⟩, ⟨d, hd⟩, fun e => hne (congrArg Fin.val e), ?_, ?_, ?_, hS⟩
  · simpa [gauss, List.getD_eq_getElem, hc, hd] using hs
  · rcases hu with e | e
    · exact Or.inl ((h.next_eq_iff (v := (⟨c, hc⟩, true)) (w := (⟨d, hd⟩, true))).1
        (by simpa [visitCode]))
    · exact Or.inr ((h.next_eq_iff (v := (⟨d, hd⟩, true)) (w := (⟨c, hc⟩, true))).1
        (by simpa [visitCode]))
  · rcases hl with e | e
    · exact Or.inl ((h.next_eq_iff (v := (⟨c, hc⟩, false)) (w := (⟨d, hd⟩, false))).1
        (by simpa [visitCode]))
    · exact Or.inr ((h.next_eq_iff (v := (⟨d, hd⟩, false)) (w := (⟨c, hc⟩, false))).1
        (by simpa [visitCode]))

/-- The exchange of visits of a slide is that of the Gauss diagram. -/
theorem visitCode_triangleSwap {tm tb mb : Fin W.size} (h1 : tm ≠ tb) (h2 : tb ≠ mb)
    (h3 : tm ≠ mb) (v : Fin W.size × Bool) :
    slideVisit tm tb mb (visitCode v) = visitCode (W.gauss.triangleSwap tm tb mb v) := by
  obtain ⟨a, b⟩ := v
  change _ = visitCode (Equiv.swap (tm, true) (tb, true) (Equiv.swap (tm, false) (mb, true)
    (Equiv.swap (tb, false) (mb, false) (a, b))))
  have n1 : (tm : ℕ) ≠ tb := Fin.val_ne_of_ne h1
  have n2 : (tb : ℕ) ≠ mb := Fin.val_ne_of_ne h2
  have n3 : (tm : ℕ) ≠ mb := Fin.val_ne_of_ne h3
  rcases eq_or_ne a tm with rfl | e1
  · cases b <;>
      simp [Equiv.swap_apply_def, slideVisit, visitCode, h1, h2.symm, h3, h3.symm]
    omega
  rcases eq_or_ne a tb with rfl | e2
  · cases b <;>
      simp [Equiv.swap_apply_def, slideVisit, visitCode, h1.symm, h2, h2.symm, h3.symm]
    (repeat' split) <;> omega
  rcases eq_or_ne a mb with rfl | e3
  · cases b <;>
      simp [Equiv.swap_apply_def, slideVisit, visitCode, h1.symm, h2.symm] <;>
      ((repeat' split) <;> omega)
  have m1 : (a : ℕ) ≠ tm := Fin.val_ne_of_ne e1
  have m2 : (a : ℕ) ≠ tb := Fin.val_ne_of_ne e2
  have m3 : (a : ℕ) ≠ mb := Fin.val_ne_of_ne e3
  have hfix : ∀ u w : Fin W.size × Bool, u.1 ≠ a → w.1 ≠ a → Equiv.swap u w (a, b) = (a, b) :=
    fun u w hu hw => Equiv.swap_apply_of_ne_of_ne (fun e => hu (congrArg Prod.fst e).symm)
      fun e => hw (congrArg Prod.fst e).symm
  rw [hfix (tb, false) (mb, false) e2.symm e3.symm, hfix (tm, false) (mb, true) e1.symm e3.symm,
    hfix (tm, true) (tb, true) e1.symm e2.symm]
  have hz : visitCode (a, b) / 2 = (a : ℕ) := visitCode_div_two _
  generalize visitCode (a, b) = z at hz ⊢
  unfold slideVisit
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]

/-- The exchange of visits of a slide is an involution. -/
theorem slideVisit_slideVisit {tm tb mb : ℕ} (h1 : tm ≠ tb) (h2 : tb ≠ mb) (h3 : tm ≠ mb)
    (x : ℕ) : slideVisit tm tb mb (slideVisit tm tb mb x) = x := by
  have h : ∀ {x y}, slideVisit tm tb mb x = y → slideVisit tm tb mb y = x →
      slideVisit tm tb mb (slideVisit tm tb mb x) = x := fun e e' => by rw [e, e']
  rcases eq_or_ne x (2 * tm + 1) with rfl | e1
  · refine h (y := 2 * tb + 1) ?_ ?_ <;> unfold slideVisit <;> split_ifs <;> omega
  rcases eq_or_ne x (2 * tb + 1) with rfl | e2
  · refine h (y := 2 * tm + 1) ?_ ?_ <;> unfold slideVisit <;> split_ifs <;> omega
  rcases eq_or_ne x (2 * tm) with rfl | e3
  · refine h (y := 2 * mb + 1) ?_ ?_ <;> unfold slideVisit <;> split_ifs <;> omega
  rcases eq_or_ne x (2 * mb + 1) with rfl | e4
  · refine h (y := 2 * tm) ?_ ?_ <;> unfold slideVisit <;> split_ifs <;> omega
  rcases eq_or_ne x (2 * tb) with rfl | e5
  · refine h (y := 2 * mb) ?_ ?_ <;> unfold slideVisit <;> split_ifs <;> omega
  rcases eq_or_ne x (2 * mb) with rfl | e6
  · refine h (y := 2 * tb) ?_ ?_ <;> unfold slideVisit <;> split_ifs <;> omega
  refine h (y := x) ?_ ?_ <;> unfold slideVisit <;> split_ifs <;> omega

/-- The third move at three crossings. -/
theorem isThirdMove_of_isTriangleAt (h : W.Valid) {tm tb mb : ℕ}
    (ht : W.isTriangleAt tm tb mb) (hV : (W.slid tm tb mb).Valid) :
    W.gauss.IsThirdMove (W.slid tm tb mb).gauss := by
  simp only [isTriangleAt, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨h₁, h₂, h₃, n₁, n₂, n₃⟩, hT⟩, hM⟩, hB⟩, hs₁⟩, hs₂⟩ := ht
  obtain ⟨a, rfl⟩ : ∃ a : Fin W.size, (a : ℕ) = tm := ⟨⟨tm, h₁⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b : Fin W.size, (b : ℕ) = tb := ⟨⟨tb, h₂⟩, rfl⟩
  obtain ⟨c, rfl⟩ : ∃ c : Fin W.size, (c : ℕ) = mb := ⟨⟨mb, h₃⟩, rfl⟩
  have hab : a ≠ b := fun e => n₁ (congrArg Fin.val e)
  have hbc : b ≠ c := fun e => n₂ (congrArg Fin.val e)
  have hac : a ≠ c := fun e => n₃ (congrArg Fin.val e)
  have nx : ∀ (u w : Fin W.size) (β γ : Bool),
      W.nextVisit (2 * (u : ℕ) + (if β = true then 1 else 0)) =
          2 * (w : ℕ) + (if γ = true then 1 else 0) →
        W.gauss.next (u, β) = (w, γ) := fun u w β γ e => h.next_eq_iff.1 e
  have key : ∀ x y z w : Bool, (x == y) = (z == w) → (x = y ↔ z = w) := by decide
  refine ⟨a, b, c, hab, hbc, hac, W.nextVisit (2 * a + 1) == 2 * b + 1,
    W.nextVisit (2 * a) == 2 * c + 1, W.nextVisit (2 * b) == 2 * c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs with e
    · exact nx a b true true (by simpa using e)
    · exact nx b a true true (by simpa using hT.resolve_left (by simpa using e))
  · split_ifs with e
    · exact nx a c false true (by simpa using e)
    · exact nx c a true false (by simpa using hM.resolve_left (by simpa using e))
  · split_ifs with e
    · exact nx b c false false (by simpa using e)
    · exact nx c b false false (by simpa using hB.resolve_left (by simpa using e))
  · rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at hs₁
    exact key _ _ _ _ hs₁
  · rw [List.getD_eq_getElem _ _ h₂, List.getD_eq_getElem _ _ h₃] at hs₂
    exact key _ _ _ _ hs₂
  · refine ⟨rfl, Equiv.refl _, fun _ => rfl, fun v => visitCode_injective ?_⟩
    have hsw := visitCode_triangleSwap (W := W) hab hbc hac
    have hinv : ∀ w, W.gauss.triangleSwap a b c (W.gauss.triangleSwap a b c w) = w := fun w =>
      visitCode_injective ((hsw _).symm.trans ((congrArg _ (hsw w).symm).trans
        (slideVisit_slideVisit n₁ n₂ n₃ _)))
    show visitCode ((W.slid a b c).gauss.next v) =
      visitCode (W.gauss.triangleSwap a b c (W.gauss.next (W.gauss.triangleSwap a b c v)))
    refine (hV.visitCode_next v).trans ?_
    refine (congrArg _ ((congrArg visitCode (hinv v)).symm.trans (hsw _).symm)).trans ?_
    refine (formPerm_map_apply h.nodup hV.nodup (h.visitCode_mem _)).trans ?_
    exact (congrArg _ (h.visitCode_next _).symm).trans (hsw _)

/-- The first visits name no crossing twice. -/
theorem firstVisits_nodup : ∀ l : List ℕ, (firstVisits l).Nodup
  | [] => List.nodup_nil
  | c :: cs => List.nodup_cons.2
      ⟨fun h => by simp at h, (firstVisits_nodup cs).filter _⟩

/-- The first visits name the crossings of the list. -/
theorem mem_firstVisits : ∀ {l : List ℕ} {c : ℕ}, c ∈ firstVisits l ↔ c ∈ l
  | [], c => Iff.rfl
  | d :: l, c => by
    simp only [firstVisits, List.mem_cons, List.mem_filter, mem_firstVisits (l := l),
      bne_iff_ne]
    tauto

/-- A turn is an isomorphism of Gauss diagrams. -/
theorem isIso_turned (h : W.Valid) (r : ℕ) (hV : (W.turned r).Valid) :
    W.gauss.IsIso (W.turned r).gauss := by
  set R : SignedWord := ⟨W.word.rotate r, W.signs⟩
  have hR : R.Valid := (List.rotate_perm W.word r).trans h
  have hg : R.gauss.next = W.gauss.next := Equiv.ext fun v => visitCode_injective <| by
    refine (hR.visitCode_next v).trans (Eq.trans ?_ (h.visitCode_next v).symm)
    show (W.word.rotate r).formPerm (visitCode v) = _
    exact DFunLike.congr_fun (List.formPerm_rotate _ h.nodup r) _
  have hmem : ∀ a : Fin R.size, (a : ℕ) ∈ firstVisits (R.word.map (· / 2)) := fun a =>
    mem_firstVisits.2 (List.mem_map.2 ⟨2 * a, hR.mem_word_iff.2 (by omega), by omega⟩)
  have hE : R.gauss.IsErasure (W.turned r).gauss ∅ :=
    exists_erasure_renumber hR (firstVisits_nodup _) (fun c hc => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (mem_firstVisits.1 hc)
      have := hR.mem_word_iff.1 hx
      omega) hV fun a => iff_of_false (Finset.notMem_empty a) (not_not_intro (hmem a))
  obtain ⟨-, e, hrange, hpos, hnext⟩ := hE
  have hb : Bijective e := ⟨e.injective, fun a => (hrange a).2 (Finset.notMem_empty a)⟩
  have hI : (W.turned r).gauss.IsIso W.gauss := by
    refine ⟨?_, Equiv.ofBijective e hb, fun a => (hpos a).symm, fun v => ?_⟩
    · show (if (W.turned r).size = 0 then 1 else 0) = if W.size = 0 then 1 else 0
      have hcard : (W.turned r).size = W.size :=
        ((Fintype.card_fin _).symm.trans (Fintype.card_congr (Equiv.ofBijective e hb))).trans
          (Fintype.card_fin _)
      rw [hcard]
    · obtain ⟨k, hk, hk1, hk2⟩ := hnext v
      obtain rfl : k = 1 := by
        by_contra hne
        exact Finset.notMem_empty _ (hk2 1 one_pos (by omega))
      rw [← hg]
      exact hk1
  exact hI.symm

/-- **An accepted witness is a move** between the Gauss diagrams of the two words, in one of the
two directions. -/
theorem virtualStep_of_move? (h : W.Valid) {m : Move} {V : SignedWord}
    (hm : W.move? m = some V) (hV : V.Valid) :
    W.gauss.VirtualStep V.gauss ∨ V.gauss.VirtualStep W.gauss := by
  cases m with
  | eraseLoop c =>
    simp only [move?, Option.ite_none_right_eq_some, Option.some.injEq] at hm
    obtain ⟨hc, rfl⟩ := hm
    exact Or.inl (Or.inr (Or.inl (isFirstMove_of_isLoopAt h hc hV)))
  | eraseBigon c d =>
    simp only [move?, Option.ite_none_right_eq_some, Option.some.injEq] at hm
    obtain ⟨hc, rfl⟩ := hm
    exact Or.inl (Or.inr (Or.inr (Or.inl (isSecondMove_of_isBigonAt h hc hV))))
  | insertLoop k u s =>
    simp only [move?, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
      decide_eq_true_eq] at hm
    obtain ⟨⟨hc, he⟩, rfl⟩ := hm
    have := isFirstMove_of_isLoopAt hV hc (he.symm ▸ h)
    rw [he] at this
    exact Or.inr (Or.inr (Or.inl this))
  | insertBigon k l a s =>
    simp only [move?, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
      decide_eq_true_eq] at hm
    obtain ⟨⟨hc, he⟩, rfl⟩ := hm
    have := isSecondMove_of_isBigonAt hV hc (he.symm ▸ h)
    rw [he] at this
    exact Or.inr (Or.inr (Or.inr (Or.inl this)))
  | slide tm tb mb =>
    simp only [move?, Option.ite_none_right_eq_some, Option.some.injEq] at hm
    obtain ⟨hc, rfl⟩ := hm
    exact Or.inl (Or.inr (Or.inr (Or.inr (isThirdMove_of_isTriangleAt h hc hV))))
  | turn r =>
    simp only [move?, Option.some.injEq] at hm
    obtain rfl := hm
    exact Or.inl (Or.inl (isIso_turned h r hV))

end VolumeConjecture.Expansion.SignedWord
