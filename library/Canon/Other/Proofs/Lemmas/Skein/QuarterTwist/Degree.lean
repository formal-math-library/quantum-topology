import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.Orientation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar

/-!
# The degree of a chord diagram modulo four

The signs of the crossings of a list of chords with ends in a linear order, each chord read from
its smaller end and the uppermost first, and the ranks of these smaller ends give a degree modulo
four. One smoothing of a crossing raises it by one and the other lowers it by one.
-/

namespace Canon.ChordCalculus

variable {α : Type*} [LinearOrder α]

open Classical in
/-- One if the point lies between the ends of the chord. -/
noncomputable def betweenNum (x : α × α) (t : α) : ZMod 4 := if Between x t then 1 else 0

/-- The sign of the crossing of the first chord over the second, each read from its smaller end;
zero if they do not cross. -/
noncomputable def chordSign (x y : α × α) : ZMod 4 :=
  betweenNum x (min y.1 y.2) - betweenNum x (max y.1 y.2)

/-- The sum of the signs of the crossings of a list of chords, the uppermost first. -/
noncomputable def crossingSignSum : List (α × α) → ZMod 4
  | [] => 0
  | x :: r => (r.map (chordSign x)).sum + crossingSignSum r

/-- The number of points of a list below a point. -/
def numBelow (S : List α) (t : α) : ℕ := S.countP fun s => decide (s < t)

/-- The total rank of the smaller ends of the chords among all ends. -/
def startRank (l : List (α × α)) : ℕ :=
  (l.map fun x => numBelow (ends l) (min x.1 x.2)).sum

/-- The degree of a list of chords. -/
noncomputable def twistDegree (l : List (α × α)) : ZMod 4 :=
  crossingSignSum l + 2 * (startRank l : ZMod 4)

lemma chordSign_swap_left (x y : α × α) : chordSign x.swap y = chordSign x y := by
  simp [chordSign, betweenNum, Between, or_comm]

lemma chordSign_swap_right (x y : α × α) : chordSign x y.swap = chordSign x y := by
  simp [chordSign, min_comm, max_comm]

/-- Chords that do not cross have sign zero. -/
lemma chordSign_eq_zero {x y : α × α} (h : ¬Crosses x y) : chordSign x y = 0 := by
  rw [Crosses, not_not] at h
  simp only [chordSign, betweenNum]
  rcases le_total y.1 y.2 with hy | hy
  · rw [min_eq_left hy, max_eq_right hy, propext h, sub_self]
  · rw [min_eq_right hy, max_eq_left hy, propext h, sub_self]

/-- The signs of one list above another. -/
noncomputable def signBetween (l m : List (α × α)) : ZMod 4 :=
  (l.map fun x => (m.map (chordSign x)).sum).sum

lemma crossingSignSum_append (l m : List (α × α)) :
    crossingSignSum (l ++ m) = crossingSignSum l + crossingSignSum m + signBetween l m := by
  induction l with
  | nil => simp [crossingSignSum, signBetween]
  | cons x r ih =>
    simp only [List.cons_append, crossingSignSum, ih, signBetween, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons]
    ring

/-- The signs of a list with two neighbouring chords set apart. -/
lemma crossingSignSum_middle (pre post : List (α × α)) (x y : α × α) :
    crossingSignSum (pre ++ x :: y :: post) = crossingSignSum pre + crossingSignSum post +
        signBetween pre post +
      chordSign x y + (pre.map fun e => chordSign e x + chordSign e y).sum +
      (post.map fun e => chordSign x e + chordSign y e).sum := by
  simp only [crossingSignSum_append, signBetween, crossingSignSum, List.map_cons, List.sum_cons,
      List.sum_map_add]
  ring

lemma numBelow_perm {S T : List α} (h : S.Perm T) (t : α) : numBelow S t = numBelow T t :=
    h.countP_eq _

lemma numBelow_append (S T : List α) (t : α) : numBelow (S ++ T) t = numBelow S t + numBelow T t :=
  List.countP_append ..

/-- The start ranks of a list with two neighbouring chords set apart. -/
lemma startRank_middle (pre post : List (α × α)) (x y : α × α) {S : List α}
    (h : (ends (pre ++ x :: y :: post)).Perm S) :
    startRank (pre ++ x :: y :: post) =
      ((pre ++ post).map fun e => numBelow S (min e.1 e.2)).sum + numBelow S (min x.1 x.2) +
        numBelow S (min y.1 y.2) := by
  simp only [startRank, numBelow_perm h, List.map_append, List.map_cons, List.sum_append,
    List.sum_cons]
  ring

/-- Turning a chord round keeps the degree. -/
theorem twistDegree_flip (pre post : List (α × α)) (a b : α) :
    twistDegree (pre ++ (b, a) :: post) = twistDegree (pre ++ (a, b) :: post) := by
  have h : (ends (pre ++ (b, a) :: post)).Perm (ends (pre ++ (a, b) :: post)) := by
    simpa using List.Perm.append_left (ends pre) (List.Perm.swap a b (ends post))
  have e₁ : ∀ z, chordSign (b, a) z = chordSign (a, b) z := chordSign_swap_left (a, b)
  have e₂ : ∀ z, chordSign z (b, a) = chordSign z (a, b) := fun z => chordSign_swap_right z (a, b)
  simp only [twistDegree, crossingSignSum_append, crossingSignSum, signBetween, List.map_cons,
      List.sum_cons,
    funext e₁, e₂, startRank, numBelow_perm h, List.map_append, List.sum_append, min_comm b a]

/-- Exchanging two neighbouring chords that do not cross keeps the degree. -/
theorem twistDegree_swap (pre post : List (α × α)) {x y : α × α} (hxy : ¬Crosses x y)
    (hn : [x.1, x.2, y.1, y.2].Nodup) :
    twistDegree (pre ++ y :: x :: post) = twistDegree (pre ++ x :: y :: post) := by
  have h : (ends (pre ++ y :: x :: post)).Perm (ends (pre ++ x :: y :: post)) :=
    ends_perm ((List.Perm.swap x y post).append_left pre)
  rw [twistDegree, twistDegree, crossingSignSum_middle, crossingSignSum_middle,
    startRank_middle pre post y x h, startRank_middle pre post x y (List.Perm.refl _),
    chordSign_eq_zero hxy, chordSign_eq_zero fun hyx => hxy ((crosses_comm hn).2 hyx)]
  simp only [List.sum_map_add]
  push_cast
  ring

lemma two_mul_betweenNum_sub {b c : α} (hbc : b < c) {e : α × α} (h1 : e.1 ≠ b) (h2 : e.1 ≠ c)
    (h3 : e.2 ≠ b) (h4 : e.2 ≠ c) :
    2 * (betweenNum e c - betweenNum e b) =
      2 * (betweenNum (b, c) e.1 + betweenNum (b, c) e.2) := by
  obtain ⟨p, q⟩ := e
  dsimp only at *
  simp only [betweenNum, Between]
  split_ifs <;> first | decide | grind

lemma two_mul_betweenNum_min_max (x e : α × α) :
    2 * (betweenNum x (max e.1 e.2) - betweenNum x (min e.1 e.2)) =
      2 * (betweenNum x e.1 + betweenNum x e.2) := by
  rcases le_total e.1 e.2 with h | h
  · rw [max_eq_right h, min_eq_left h]
    simp only [betweenNum]
    split_ifs <;> decide
  · rw [max_eq_left h, min_eq_right h]
    simp only [betweenNum]
    split_ifs <;> decide

lemma betweenNum_smoothA {a b c d t : α} (hab : a < b) (hbc : b < c) (hcd : c < d) (hb : t ≠ b)
    (hc : t ≠ c) :
    betweenNum (a, b) t + betweenNum (c, d) t + 2 * betweenNum (b, c) t =
      betweenNum (a, c) t + betweenNum (b, d) t := by
  simp only [betweenNum, Between]
  split_ifs <;> first | decide | grind

lemma betweenNum_smoothB {a b c d t : α} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    betweenNum (a, d) t + betweenNum (b, c) t = betweenNum (a, c) t + betweenNum (b, d) t := by
  simp only [betweenNum, Between]
  split_ifs <;> first | decide | grind

/-- The number of ends of further chords between two points, and the ranks of the two points. -/
lemma numBelow_eq_add {a b c d : α} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {r : List (α × α)} (hn : (a :: c :: b :: d :: ends r).Nodup) :
    (numBelow (a :: c :: b :: d :: ends r) c : ZMod 4) = numBelow (a :: c :: b :: d :: ends r) b + 1
        +
      (r.map fun e => betweenNum (b, c) e.1 + betweenNum (b, c) e.2).sum := by
  have key : ∀ T : List α, b ∉ T →
      (numBelow T c : ZMod 4) = numBelow T b + (T.map (betweenNum (b, c))).sum := by
    intro T
    induction T with
    | nil => simp [numBelow]
    | cons t T ih =>
      intro hb
      simp only [List.mem_cons, not_or] at hb
      simp only [numBelow, List.countP_cons, Nat.cast_add, decide_eq_true_eq, List.map_cons,
        List.sum_cons] at ih ⊢
      rw [ih hb.2]
      simp only [betweenNum, Between]
      split_ifs <;> push_cast <;> grind
  have hb : b ∉ ends r := by simp only [List.nodup_cons, List.mem_cons] at hn; tauto
  have hr : ∀ s : List (α × α), ((ends s).map (betweenNum (b, c))).sum =
      (s.map fun e => betweenNum (b, c) e.1 + betweenNum (b, c) e.2).sum := by
    intro s
    induction s with
    | nil => rfl
    | cons e s ih => simp [ih, add_assoc]
  rw [← hr]
  have h := key _ hb
  simp only [numBelow, List.countP_cons, hab, hbc, hab.trans hbc, hcd.le.not_gt, hbc.le.not_gt,
    (hbc.trans hcd).le.not_gt, lt_irrefl, decide_true, decide_false, if_true, Bool.false_eq_true,
    if_false] at h ⊢
  push_cast
  linear_combination h

variable {pre post : List (α × α)} {a b c d : α}

/-- The two smoothings of a crossing whose upper chord starts first: the degree rises and drops. -/
theorem twistDegree_smooth (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hn : (ends (pre ++ (a, c) :: (b, d) :: post)).Nodup) :
    twistDegree (pre ++ (a, b) :: (c, d) :: post) =
        twistDegree (pre ++ (a, c) :: (b, d) :: post) + 1 ∧
      twistDegree (pre ++ (a, d) :: (b, c) :: post) =
        twistDegree (pre ++ (a, c) :: (b, d) :: post) - 1 ∧
      twistDegree (pre ++ (a, b) :: (c, d) :: post) =
        twistDegree (pre ++ (b, d) :: (a, c) :: post) - 1 ∧
      twistDegree (pre ++ (a, d) :: (b, c) :: post) =
        twistDegree (pre ++ (b, d) :: (a, c) :: post) + 1 := by
  set S := a :: c :: b :: d :: ends (pre ++ post) with hS
  have p₀ : (ends (pre ++ (a, c) :: (b, d) :: post)).Perm S :=
    ends_perm (List.perm_middle.trans (List.perm_middle.cons _))
  have pA := (ends_smoothA pre post a b c d).symm.trans p₀
  have pB : (ends (pre ++ (a, d) :: (b, c) :: post)).Perm S := by
    refine List.Perm.trans ?_ ((ends_smoothB pre post a b c d).symm.trans p₀)
    exact ends_middle_perm (((List.Perm.swap c b []).cons d).cons a)
  have p₁ : (ends (pre ++ (b, d) :: (a, c) :: post)).Perm S :=
    (ends_perm ((List.Perm.swap _ _ post).append_left pre)).trans p₀
  have hnS : S.Nodup := p₀.nodup_iff.1 hn
  have hr := numBelow_eq_add hab hbc hcd hnS
  have hout : ∀ e ∈ pre ++ post, e.1 ≠ b ∧ e.1 ≠ c ∧ e.2 ≠ b ∧ e.2 ≠ c := by
    intro e he
    have := hnS
    simp only [S, List.nodup_cons, List.mem_cons, not_or] at this
    obtain ⟨h1, h2⟩ := mem_ends_of_mem he
    grind
  -- further chords above
  have hpre : (pre.map fun e => chordSign e (a, b) + chordSign e (c, d)).sum =
      (pre.map fun e => chordSign e (a, c) + chordSign e (b, d)).sum +
        2 * (pre.map fun e => betweenNum (b, c) e.1 + betweenNum (b, c) e.2).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    obtain ⟨h1, h2, h3, h4⟩ := hout e (List.mem_append_left _ he)
    simp only [chordSign, min_eq_left hab.le, max_eq_right hab.le, min_eq_left hcd.le,
      max_eq_right hcd.le, min_eq_left (hab.trans hbc).le, max_eq_right (hab.trans hbc).le,
      min_eq_left (hbc.trans hcd).le, max_eq_right (hbc.trans hcd).le]
    linear_combination two_mul_betweenNum_sub hbc h1 h2 h3 h4
  have hpreB : (pre.map fun e => chordSign e (a, d) + chordSign e (b, c)).sum =
      (pre.map fun e => chordSign e (a, c) + chordSign e (b, d)).sum := by
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    simp only [chordSign, min_eq_left (hab.trans (hbc.trans hcd)).le,
      max_eq_right (hab.trans (hbc.trans hcd)).le, min_eq_left hbc.le, max_eq_right hbc.le,
      min_eq_left (hab.trans hbc).le, max_eq_right (hab.trans hbc).le,
      min_eq_left (hbc.trans hcd).le, max_eq_right (hbc.trans hcd).le]
    ring
  -- further chords below
  have hpost : (post.map fun e => chordSign (a, b) e + chordSign (c, d) e).sum =
      (post.map fun e => chordSign (a, c) e + chordSign (b, d) e).sum +
        2 * (post.map fun e => betweenNum (b, c) e.1 + betweenNum (b, c) e.2).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    obtain ⟨h1, h2, h3, h4⟩ := hout e (List.mem_append_right _ he)
    have m1 : min e.1 e.2 ≠ b ∧ min e.1 e.2 ≠ c ∧ max e.1 e.2 ≠ b ∧ max e.1 e.2 ≠ c := by grind
    simp only [chordSign]
    linear_combination two_mul_betweenNum_min_max (b, c) e +
      betweenNum_smoothA hab hbc hcd m1.1 m1.2.1 - betweenNum_smoothA hab hbc hcd m1.2.2.1 m1.2.2.2
  have hpostB : (post.map fun e => chordSign (a, d) e + chordSign (b, c) e).sum =
      (post.map fun e => chordSign (a, c) e + chordSign (b, d) e).sum := by
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    simp only [chordSign]
    linear_combination betweenNum_smoothB (t := min e.1 e.2) hab hbc hcd -
      betweenNum_smoothB (t := max e.1 e.2) hab hbc hcd
  have hz : chordSign (a, b) (c, d) = 0 ∧ chordSign (a, d) (b, c) = 0 ∧
      chordSign (a, c) (b, d) = 1 ∧ chordSign (b, d) (a, c) = -1 := by
    simp only [chordSign, betweenNum, Between, min_eq_left hcd.le, max_eq_right hcd.le,
      min_eq_left hbc.le, max_eq_right hbc.le, min_eq_left (hab.trans hbc).le,
      max_eq_right (hab.trans hbc).le, min_eq_left (hbc.trans hcd).le,
      max_eq_right (hbc.trans hcd).le]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | decide | grind
  have h4 : (4 : ZMod 4) = 0 := by decide
  simp only [twistDegree, crossingSignSum_middle, hpre, hpreB, hpost, hpostB, hz,
    startRank_middle pre post _ _ pA, startRank_middle pre post _ _ pB,
    startRank_middle pre post _ _ p₀, startRank_middle pre post _ _ p₁, min_eq_left hab.le,
    min_eq_left hcd.le, min_eq_left (hab.trans (hbc.trans hcd)).le, min_eq_left hbc.le,
    min_eq_left (hab.trans hbc).le, min_eq_left (hbc.trans hcd).le,
    List.sum_map_add (l := pre), List.sum_map_add (l := post)]
  simp only [List.map_append, List.sum_append, List.sum_map_add, ← hS] at hr
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (norm := (ring_nf; reduce_mod_char)) 2 * hr
  · ring
  · linear_combination (norm := (ring_nf; reduce_mod_char)) 2 * hr
  · ring

end Canon.ChordCalculus
