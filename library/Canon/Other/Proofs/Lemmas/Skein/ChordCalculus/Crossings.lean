import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic.Linarith

/-!
# Crossings of chords with endpoints in a linear order

A chord is a pair of points of a linear order, read as points on the boundary line of a half
plane. Two chords cross when their ends interleave. Replacing two crossing chords by either
smoothing, the two other pairings of their four ends, lowers the number of crossings of a list
of chords with distinct ends.
-/

namespace Canon.ChordCalculus

variable {α : Type*} [LinearOrder α]

/-- The point lies strictly between the two ends of the chord. -/
def Between (x : α × α) (p : α) : Prop := (x.1 < p ∧ p < x.2) ∨ (x.2 < p ∧ p < x.1)

/-- The two chords have interleaved ends. -/
def Crosses (x y : α × α) : Prop := ¬(Between x y.1 ↔ Between x y.2)

open Classical in
/-- One if the chords cross, otherwise zero. -/
noncomputable def crossNum (x y : α × α) : ℕ := if Crosses x y then 1 else 0

/-- The number of ordered pairs of crossing chords in a list. -/
noncomputable def crossCount (l : List (α × α)) : ℕ :=
  (l.map fun x => (l.map (crossNum x)).sum).sum

lemma crosses_swap_left (x y : α × α) : Crosses x.swap y ↔ Crosses x y := by
  simp only [Crosses, Between, Prod.fst_swap, Prod.snd_swap, or_comm]

lemma crosses_swap_right (x y : α × α) : Crosses x y.swap ↔ Crosses x y := by
  simp only [Crosses, Prod.fst_swap, Prod.snd_swap, iff_comm]

lemma not_crosses_self (x : α × α) : ¬Crosses x x := by simp [Crosses, Between]

/-- Crossing is symmetric on chords with four distinct ends. -/
lemma crosses_comm {x y : α × α} (h : [x.1, x.2, y.1, y.2].Nodup) :
    Crosses x y ↔ Crosses y x := by
  obtain ⟨a, c⟩ := x
  obtain ⟨b, d⟩ := y
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at h
  simp only [Crosses, Between]
  grind

/-- Two new chords of a smoothing cross a further chord at most as often as the crossing chords
that they replace. -/
lemma crossNum_smooth_le {a b c d : α} (hx : Crosses (a, c) (b, d)) {e : α × α}
    (h : [a, c, b, d, e.1, e.2].Nodup) :
    crossNum (a, b) e + crossNum (c, d) e ≤ crossNum (a, c) e + crossNum (b, d) e := by
  obtain ⟨p, q⟩ := e
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at h
  have key : ¬((Between (p, q) a ↔ Between (p, q) c) ∧ (Between (p, q) b ↔ Between (p, q) d) ∧
      ¬(Between (p, q) a ↔ Between (p, q) b)) := by
    rintro ⟨h1, h2, h3⟩
    simp only [Crosses, Between] at *
    by_cases hA : p < a ∧ a < q ∨ q < a ∧ a < p <;>
      simp only [hA, true_iff, false_iff] at h1 h3 <;> grind
  have e1 : ∀ u v : α, [u, v, p, q].Nodup →
      (Crosses (u, v) (p, q) ↔ ¬(Between (p, q) u ↔ Between (p, q) v)) :=
    fun u v huv => crosses_comm (x := (u, v)) (y := (p, q)) huv
  have nd : ∀ {u v : α}, u ≠ v → u ≠ p → u ≠ q → v ≠ p → v ≠ q → p ≠ q →
      [u, v, p, q].Nodup := by
    intros
    simp [List.nodup_cons, *]
  have f1 := e1 a b (by apply nd <;> grind)
  have f2 := e1 c d (by apply nd <;> grind)
  have f3 := e1 a c (by apply nd <;> grind)
  have f4 := e1 b d (by apply nd <;> grind)
  clear e1 nd h hx
  simp only [crossNum]
  generalize Between (p, q) a = A, Between (p, q) b = B, Between (p, q) c = C,
    Between (p, q) d = D at key f1 f2 f3 f4
  split_ifs <;> grind

/-- The two chords of a smoothing of a crossing do not cross. -/
lemma not_crosses_smooth {a b c d : α} (hx : Crosses (a, c) (b, d))
    (h : [a, c, b, d].Nodup) : ¬Crosses (a, b) (c, d) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at h
  simp only [Crosses, Between] at *
  grind

open Classical in
/-- Turning a chord round does not change the crossing numbers with it. -/
lemma crossNum_swap (x y : α × α) :
    crossNum x.swap y = crossNum x y ∧ crossNum x y.swap = crossNum x y := by
  simp only [crossNum, crosses_swap_left, crosses_swap_right, and_self]

/-- The number of crossings depends only on the chords up to order. -/
lemma crossCount_perm {l l' : List (α × α)} (h : l.Perm l') : crossCount l = crossCount l' := by
  unfold crossCount
  rw [(h.map _).sum_eq]
  congr 1
  exact List.map_congr_left fun x _ => (h.map _).sum_eq

lemma crossCount_cons_cons (x y : α × α) (r : List (α × α)) :
    crossCount (x :: y :: r) = crossNum x y + crossNum y x + crossCount r +
      (r.map fun e => crossNum x e + crossNum y e + (crossNum e x + crossNum e y)).sum := by
  simp only [crossCount, List.map_cons, List.sum_cons, List.sum_map_add]
  have hs : ∀ z : α × α, crossNum z z = 0 := fun z => if_neg (not_crosses_self z)
  rw [hs x, hs y]
  omega

/-- Smoothing a crossing lowers the number of crossings. -/
lemma crossCount_smooth_lt {a b c d : α} {r : List (α × α)} (hx : Crosses (a, c) (b, d))
    (h : (((a, c) :: (b, d) :: r).flatMap fun z => [z.1, z.2]).Nodup) :
    crossCount ((a, b) :: (c, d) :: r) < crossCount ((a, c) :: (b, d) :: r) := by
  have h4 : [a, c, b, d].Nodup := h.sublist (by simp)
  have h6 : ∀ e ∈ r, [a, c, b, d, e.1, e.2].Nodup := by
    intro e he
    refine h.sublist ?_
    obtain ⟨s, t, rfl⟩ := List.append_of_mem he
    simp only [List.flatMap_cons, List.flatMap_append, List.cons_append, List.nil_append,
      List.cons_sublist_cons]
    exact List.Sublist.trans (by simp) (List.sublist_append_right _ _)
  rw [crossCount_cons_cons, crossCount_cons_cons]
  have hle : (r.map fun e => crossNum (a, b) e + crossNum (c, d) e +
        (crossNum e (a, b) + crossNum e (c, d))).sum ≤
      (r.map fun e => crossNum (a, c) e + crossNum (b, d) e +
        (crossNum e (a, c) + crossNum e (b, d))).sum := by
    refine List.sum_le_sum fun e he => ?_
    have h' := h6 e he
    have key := crossNum_smooth_le hx h'
    have hcomm : ∀ u v : α, [u, v, e.1, e.2].Nodup → crossNum e (u, v) = crossNum (u, v) e := by
      intro u v huv
      have := crosses_comm (x := (u, v)) (y := e) huv
      simp only [crossNum]
      split_ifs <;> first | rfl | tauto
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at h'
    rw [hcomm a b, hcomm c d, hcomm a c, hcomm b d]
    · omega
    all_goals simp [List.nodup_cons]; grind
  have hnew : crossNum (a, b) (c, d) = 0 := if_neg (not_crosses_smooth hx h4)
  have hnew' : crossNum (c, d) (a, b) = 0 := by
    have h4' : [a, b, c, d].Nodup := by
      exact (List.Perm.cons a (List.Perm.swap c b [d])).nodup_iff.2 h4
    rw [crossNum, if_neg]
    rw [← crosses_comm (x := (a, b)) (y := (c, d)) h4']
    exact not_crosses_smooth hx h4
  have hold : crossNum (a, c) (b, d) = 1 := if_pos hx
  omega

/-- The other smoothing of a crossing lowers the number of crossings too. -/
lemma crossCount_smooth_lt' {a b c d : α} {r : List (α × α)} (hx : Crosses (a, c) (b, d))
    (h : (((a, c) :: (b, d) :: r).flatMap fun z => [z.1, z.2]).Nodup) :
    crossCount ((a, d) :: (c, b) :: r) < crossCount ((a, c) :: (b, d) :: r) := by
  refine (crossCount_smooth_lt (c := c) (b := d) (d := b) ?_ ?_).trans_eq ?_
  · exact (crosses_swap_right _ (b, d)).2 hx
  · refine (List.Perm.nodup_iff ?_).1 h
    simpa using (((List.Perm.swap d b _).cons c).cons a)
  · have e₁ : crossNum (d, b) = crossNum (b, d) := funext fun z => (crossNum_swap (b, d) z).1
    have e₂ : ∀ z, crossNum z (d, b) = crossNum z (b, d) := fun z => (crossNum_swap z (b, d)).2
    simp only [crossCount, List.map_cons, List.sum_cons, e₁, e₂]

end Canon.ChordCalculus
