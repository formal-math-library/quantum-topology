import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-!
# Two intervals cut out of the parameters of some curves

Finitely many parameter intervals of length one, one for each curve, are given, and inside two of
them, possibly the same, two disjoint middle intervals of one radius. What remains consists of
outer intervals: one from the base of each curve and one from the end of each middle interval.
Which outer interval is followed by which middle interval depends only on the order of the centres.

## Main definitions

* `Canon.MarkedSurface.CutLayout`, `Canon.MarkedSurface.CutLayout.mark`.
-/

noncomputable section

open Set

namespace Canon.MarkedSurface

/-- Bases of the parameter intervals and two middle intervals inside them. -/
structure CutLayout {n : ℕ} (isArc : Fin n → Bool) (k : Fin 2 → Fin n) where
  /-- The first parameter of each curve. -/
  base : Fin n → ℝ
  /-- The middle of each middle interval. -/
  centre : Fin 2 → ℝ
  /-- Half the length of the middle intervals. -/
  radius : ℝ
  radius_pos : 0 < radius
  base_eq_zero : ∀ i, isArc i = true → base i = 0
  centre_mem : ∀ m, centre m ∈ Ioo (base (k m) + radius) (base (k m) + 1 - radius)
  apart : k 0 = k 1 → 2 * radius < |centre 0 - centre 1|

namespace CutLayout

variable {n : ℕ} {isArc : Fin n → Bool} {k : Fin 2 → Fin n} (L : CutLayout isArc k)

/-- The curve of an outer interval. -/
def curveOf (k : Fin 2 → Fin n) : Fin n ⊕ Fin 2 → Fin n
  | .inl i => i
  | .inr m => k m

/-- The first parameter of an outer interval. -/
def start : Fin n ⊕ Fin 2 → ℝ
  | .inl i => L.base i
  | .inr m => L.centre m + L.radius

/-- The middle interval that follows an outer interval, if there is one. -/
def mark : Fin n ⊕ Fin 2 → Option (Fin 2)
  | .inl i => if k 0 = i ∧ (k 1 ≠ i ∨ L.centre 0 < L.centre 1) then some 0
      else if k 1 = i then some 1 else none
  | .inr m => if k m.rev = k m ∧ L.centre m < L.centre m.rev then some m.rev else none

/-- The last parameter of an outer interval. -/
def stop (o : Fin n ⊕ Fin 2) : ℝ :=
  (L.mark o).elim (L.base (curveOf k o) + 1) fun m => L.centre m - L.radius

/-- The outer interval before a middle interval. -/
def pred (m : Fin 2) : Fin n ⊕ Fin 2 :=
  if k m.rev = k m ∧ L.centre m.rev < L.centre m then .inr m.rev else .inl (k m)

/-- The last outer interval of a curve. -/
def last (i : Fin n) : Fin n ⊕ Fin 2 :=
  if k 0 = i ∧ (k 1 ≠ i ∨ L.centre 1 < L.centre 0) then .inr 0
  else if k 1 = i then .inr 1 else .inl i

lemma rev_zero_two : (0 : Fin 2).rev = 1 := rfl

lemma rev_one_two : (1 : Fin 2).rev = 0 := rfl

lemma centre_order (h : k 0 = k 1) :
    L.centre 0 + 2 * L.radius < L.centre 1 ∨ L.centre 1 + 2 * L.radius < L.centre 0 := by
  rcases lt_abs.1 (L.apart h) with h' | h'
  · right; linarith
  · left; linarith

lemma curveOf_eq_of_mark {o : Fin n ⊕ Fin 2} {m : Fin 2} (h : L.mark o = some m) :
    curveOf k o = k m := by
  rcases o with i | m' <;> simp only [mark] at h <;> split_ifs at h with h1 h2 <;>
    obtain rfl := Option.some.inj h
  exacts [h1.1.symm, h2.symm, h1.1.symm]

lemma mark_pred (m : Fin 2) : L.mark (L.pred m) = some m := by
  have h01 : k 0 = k 1 → L.centre 0 ≠ L.centre 1 := fun h e => by
    rcases L.centre_order h with h' | h' <;> linarith [L.radius_pos]
  fin_cases m <;> simp only [pred, rev_zero_two, rev_one_two, Fin.zero_eta, Fin.mk_one] <;>
    split_ifs with h <;> simp only [mark, rev_zero_two, rev_one_two] <;> split_ifs <;>
    first
      | rfl
      | (exfalso; grind)

lemma eq_pred_of_mark {o : Fin n ⊕ Fin 2} {m : Fin 2} (h : L.mark o = some m) :
    o = L.pred m := by
  have h01 : k 0 = k 1 → L.centre 0 ≠ L.centre 1 := fun h e => by
    rcases L.centre_order h with h' | h' <;> linarith [L.radius_pos]
  rcases o with i | m'
  · simp only [mark] at h
    split_ifs at h with h1 h2 <;> obtain rfl := Option.some.inj h <;>
      simp only [pred, rev_zero_two, rev_one_two] <;> split_ifs <;> grind
  · fin_cases m' <;> simp only [mark, rev_zero_two, rev_one_two, Fin.zero_eta, Fin.mk_one] at h <;>
      split_ifs at h with h1 <;> obtain rfl := Option.some.inj h <;>
      simp only [pred, rev_zero_two, rev_one_two] <;> split_ifs <;> grind

lemma mark_last (i : Fin n) : L.mark (L.last i) = none ∧ curveOf k (L.last i) = i := by
  simp only [last]
  split_ifs with h1 h2 <;> simp only [mark, curveOf, rev_zero_two, rev_one_two] <;>
    refine ⟨?_, ?_⟩ <;> try split_ifs
  all_goals grind

lemma eq_last_of_mark {o : Fin n ⊕ Fin 2} (h : L.mark o = none) :
    o = L.last (curveOf k o) := by
  have h01 : k 0 = k 1 → L.centre 0 ≠ L.centre 1 := fun h e => by
    rcases L.centre_order h with h' | h' <;> linarith [L.radius_pos]
  rcases o with i | m
  · simp only [mark] at h
    split_ifs at h
    simp only [last, curveOf]
    split_ifs <;> grind
  · fin_cases m <;> simp only [mark, rev_zero_two, rev_one_two, Fin.zero_eta, Fin.mk_one] at h <;>
      split_ifs at h <;> simp only [last, curveOf] <;> split_ifs <;> grind

lemma base_le_start (o : Fin n ⊕ Fin 2) : L.base (curveOf k o) ≤ L.start o := by
  rcases o with i | m
  · exact le_rfl
  · simp only [curveOf, start]; linarith [(L.centre_mem m).1, L.radius_pos]

lemma stop_le (o : Fin n ⊕ Fin 2) : L.stop o ≤ L.base (curveOf k o) + 1 := by
  rcases h : L.mark o with _ | m
  · simp [stop, h]
  · simp only [stop, h, Option.elim_some, L.curveOf_eq_of_mark h]
    linarith [(L.centre_mem m).2, L.radius_pos]

lemma start_lt_stop (o : Fin n ⊕ Fin 2) : L.start o < L.stop o := by
  have := L.radius_pos
  rcases h : L.mark o with _ | m
  · rcases o with i | m' <;> simp only [stop, h, Option.elim_none, start, curveOf]
    · linarith
    · linarith [(L.centre_mem m').2]
  · simp only [stop, h, Option.elim_some]
    have hk := L.curveOf_eq_of_mark h
    rcases o with i | m' <;> simp only [curveOf] at hk <;> simp only [start]
    · rw [hk]; linarith [(L.centre_mem m).1]
    · simp only [mark] at h
      split_ifs at h with h1
      obtain rfl := Option.some.inj h
      fin_cases m' <;> simp only [rev_zero_two, rev_one_two, Fin.zero_eta, Fin.mk_one] at h1 ⊢
      · rcases L.centre_order h1.1.symm with h' | h' <;> linarith [h1.2]
      · rcases L.centre_order h1.1 with h' | h' <;> linarith [h1.2]

/-- The parameters of a curve are covered by the middle and the outer intervals. -/
lemma exists_cover {i : Fin n} {r : ℝ} (hr : r ∈ Icc (L.base i) (L.base i + 1)) :
    (∃ m, k m = i ∧ |r - L.centre m| < L.radius) ∨
      ∃ o, curveOf k o = i ∧ r ∈ Icc (L.start o) (L.stop o) := by
  by_cases hm : ∃ m, k m = i ∧ |r - L.centre m| < L.radius
  · exact .inl hm
  push Not at hm
  refine .inr ?_
  have hout : ∀ m, k m = i → r ≤ L.centre m - L.radius ∨ L.centre m + L.radius ≤ r :=
    fun m h => by rcases le_abs.1 (hm m h) with h' | h' <;> [right; left] <;> linarith
  by_cases hb : ∀ m, k m = i → r ≤ L.centre m - L.radius
  · refine ⟨.inl i, rfl, hr.1, ?_⟩
    rcases h : L.mark (.inl i) with _ | m
    · simpa [stop, h, curveOf] using hr.2
    · simpa [stop, h] using hb m (L.curveOf_eq_of_mark h).symm
  push Not at hb
  obtain ⟨m, hmi, hmr⟩ := hb
  have hge := (hout m hmi).resolve_left (not_le.2 hmr)
  by_cases hn : k m.rev = i ∧ L.centre m < L.centre m.rev ∧ L.centre m.rev + L.radius ≤ r
  · refine ⟨.inr m.rev, hn.1, hn.2.2, ?_⟩
    have : L.mark (.inr m.rev) = none := if_neg fun h => by
      simp only [Fin.rev_rev] at h
      linarith [h.2, hn.2.1]
    simpa [stop, this, curveOf, hn.1] using hr.2
  · refine ⟨.inr m, hmi, hge, ?_⟩
    by_cases hs : k m.rev = k m ∧ L.centre m < L.centre m.rev
    · rcases hout m.rev (hs.1.trans hmi) with h' | h'
      · simpa [stop, mark, hs] using h'
      · exact absurd ⟨hs.1.trans hmi, hs.2, h'⟩ hn
    · simpa [stop, show L.mark (.inr m) = none from if_neg hs, curveOf, hmi] using hr.2

/-- The outer intervals keep off the middle ones and touch them only at their ends. -/
lemma radius_le {o : Fin n ⊕ Fin 2} {m : Fin 2} (hk : curveOf k o = k m) {r : ℝ}
    (hr : r ∈ Icc (L.start o) (L.stop o)) :
    L.radius ≤ |r - L.centre m| ∧ (r = L.centre m + L.radius → o = .inr m) ∧
      (r = L.centre m - L.radius → L.mark o = some m) := by
  have hR := L.radius_pos
  have hc0 := L.centre_mem 0
  have hc1 := L.centre_mem 1
  have hlt := L.start_lt_stop o
  have hord : k 0 = k 1 → _ := L.centre_order
  have key : r ≤ L.centre m - L.radius ∧ (r = L.centre m - L.radius → L.mark o = some m) ∨
      (L.centre m + L.radius ≤ r ∧ (r = L.centre m + L.radius → o = .inr m)) := by
    rcases o with i | m'
    · simp only [stop, mark, start, curveOf] at hr hk hlt ⊢
      subst hk
      fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one] at hr hlt ⊢ <;>
        split_ifs at hr hlt ⊢ <;> simp only [Option.elim_none, Option.elim_some,
            mem_Icc] at hr hlt <;>
        grind
    · simp only [stop, mark, start, curveOf] at hr hk hlt ⊢
      fin_cases m <;> fin_cases m' <;>
        simp only [Fin.zero_eta, Fin.mk_one, rev_zero_two, rev_one_two] at hr hk hlt ⊢ <;>
        split_ifs at hr hlt ⊢ <;> simp only [Option.elim_none, Option.elim_some,
            mem_Icc] at hr hlt <;>
        grind
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨le_abs.2 (.inr (by linarith)), fun e => by exfalso; linarith, h2⟩
  · exact ⟨le_abs.2 (.inl (by linarith)), h2, fun e => by exfalso; linarith⟩

/-- Two outer intervals of one curve have no common parameter. -/
lemma eq_of_mem {o o' : Fin n ⊕ Fin 2} (h : curveOf k o = curveOf k o') {r : ℝ}
    (hr : r ∈ Icc (L.start o) (L.stop o)) (hr' : r ∈ Icc (L.start o') (L.stop o')) : o = o' := by
  have hR := L.radius_pos
  have hc0 := L.centre_mem 0
  have hc1 := L.centre_mem 1
  have hord : k 0 = k 1 → _ := L.centre_order
  rcases o with i | m <;> rcases o' with i' | m'
  · exact congrArg Sum.inl h
  all_goals
    simp only [stop, mark, start, curveOf] at hr hr' h ⊢
  · subst h
    fin_cases m' <;> simp only [Fin.zero_eta, Fin.mk_one, rev_zero_two, rev_one_two] at hr hr' ⊢ <;>
      split_ifs at hr hr' <;> simp only [Option.elim_none, Option.elim_some, mem_Icc] at hr hr' <;>
      grind
  · subst h
    fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, rev_zero_two, rev_one_two] at hr hr' ⊢ <;>
      split_ifs at hr hr' <;> simp only [Option.elim_none, Option.elim_some, mem_Icc] at hr hr' <;>
      grind
  · fin_cases m <;> fin_cases m' <;>
      simp only [Fin.zero_eta, Fin.mk_one, rev_zero_two, rev_one_two] at hr hr' h ⊢ <;>
      split_ifs at hr hr' <;> simp only [Option.elim_none, Option.elim_some, mem_Icc] at hr hr' <;>
      grind

/-- The marks depend only on the order of the centres. -/
lemma mark_congr (L' : CutLayout isArc k)
    (h : k 0 = k 1 → (L.centre 0 < L.centre 1 ↔ L'.centre 0 < L'.centre 1)) :
    L'.mark = L.mark ∧ L'.pred = L.pred ∧ L'.last = L.last := by
  have ho := L.centre_order
  have ho' := L'.centre_order
  have hR := L.radius_pos
  have hR' := L'.radius_pos
  refine ⟨funext fun o => ?_, funext fun m => ?_, funext fun i => ?_⟩
  · rcases o with i | m
    · simp only [mark]; split_ifs <;> grind
    · fin_cases m <;> simp only [mark, rev_zero_two, rev_one_two, Fin.zero_eta, Fin.mk_one] <;>
        split_ifs <;> grind
  · fin_cases m <;> simp only [pred, rev_zero_two, rev_one_two, Fin.zero_eta, Fin.mk_one] <;>
      split_ifs <;> grind
  · simp only [last]; split_ifs <;> grind

end CutLayout

end Canon.MarkedSurface

end
