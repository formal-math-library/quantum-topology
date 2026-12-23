import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.SuccPred
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Staircases of lattice points

Corners `(x k, y k)` whose first coordinates, and whose second coordinates, are all distinct
modulo the period `N` of the torus are joined by staircases: from each corner horizontally, then
vertically to the next one, by unit steps. Every row and every column then carries one leg, so
two visits of a lattice point are a horizontal and a vertical passage.
-/

namespace Canon.Skein.Torus.Lattice

/-- The sums of `len` from `0` up to `k`, with sign. -/
def cumulative (len : ℤ → ℤ) (k : ℤ) : ℤ :=
  ∑ i ∈ Finset.Ico 0 k, len i - ∑ i ∈ Finset.Ico k 0, len i

/-- One more step adds its length. -/
lemma cumulative_succ (len : ℤ → ℤ) (k : ℤ) :
    cumulative len (k + 1) = cumulative len k + len k := by
  rcases le_or_gt 0 k with h | h
  · rw [cumulative, cumulative, Finset.Ico_eq_empty (show ¬ k + 1 < 0 by omega),
      Finset.Ico_eq_empty (show ¬ k < 0 by omega), ← Finset.insert_Ico_right_eq_Ico_add_one h,
      Finset.sum_insert (by simp)]
    simp [add_comm]
  · rw [cumulative, cumulative, Finset.Ico_eq_empty (show ¬ 0 < k + 1 by omega),
      Finset.Ico_eq_empty (show ¬ 0 < k by omega), ← Finset.insert_Ico_add_one_left_eq_Ico h,
      Finset.sum_insert (by simp)]
    simp only [Finset.sum_empty]
    ring

/-- A sequence that grows by `c` over a period grows by `q * c` over `q` periods. -/
lemma add_mul_period {f : ℤ → ℤ} {p c : ℤ} (hf : ∀ m, f (m + p) = f m + c) (m q : ℤ) :
    f (m + p * q) = f m + q * c := by
  induction q using Int.induction_on with
  | zero => simp
  | succ j hj =>
    rw [show m + p * (j + 1) = m + p * j + p by ring, hf, hj]
    ring
  | pred j hj =>
    have := hf (m + p * (-j - 1))
    rw [show m + p * (-(j : ℤ) - 1) + p = m + p * -(j : ℤ) by ring, hj] at this
    linear_combination -this

/-- Corners for staircases of `n` closed components on the torus of `N` by `N` lattice points:
both coordinates repeat up to turns of the torus, are distinct modulo `N` and move by less than
one turn at a time. -/
structure Corners (N n : ℕ) where
  /-- The number of corners of a component. -/
  period : ℕ
  /-- The first coordinates. -/
  x : Fin n → ℤ → ℤ
  /-- The second coordinates. -/
  y : Fin n → ℤ → ℤ
  /-- The turns of each component. -/
  shift : Fin n → ℤ × ℤ
  two_le : 2 ≤ period
  x_period : ∀ i k, x i (k + period) = x i k + (shift i).1 * N
  y_period : ∀ i k, y i (k + period) = y i k + (shift i).2 * N
  x_distinct : ∀ i j k l, (N : ℤ) ∣ x i k - x j l → i = j ∧ (period : ℤ) ∣ k - l
  y_distinct : ∀ i j k l, (N : ℤ) ∣ y i k - y j l → i = j ∧ (period : ℤ) ∣ k - l
  x_short : ∀ i k, |x i (k + 1) - x i k| < N
  y_short : ∀ i k, |y i (k + 1) - y i k| < N

namespace Corners

variable {N n : ℕ} (C : Corners N n) (i : Fin n)

/-- Two successive corners differ in the first coordinate. -/
lemma x_succ_ne (k : ℤ) : C.x i (k + 1) ≠ C.x i k := fun h => by
  have h2 := C.two_le
  obtain ⟨-, h'⟩ := C.x_distinct i i (k + 1) k (by simp [h])
  rw [add_sub_cancel_left] at h'
  have := Int.le_of_dvd one_pos h'
  omega

/-- Two successive corners differ in the second coordinate. -/
lemma y_succ_ne (k : ℤ) : C.y i (k + 1) ≠ C.y i k := fun h => by
  have h2 := C.two_le
  obtain ⟨-, h'⟩ := C.y_distinct i i (k + 1) k (by simp [h])
  rw [add_sub_cancel_left] at h'
  have := Int.le_of_dvd one_pos h'
  omega

/-- The length of the horizontal leg after a corner. -/
def xLength (k : ℤ) : ℤ := |C.x i (k + 1) - C.x i k|

/-- The length of the vertical leg before the next corner. -/
def yLength (k : ℤ) : ℤ := |C.y i (k + 1) - C.y i k|

/-- Horizontal legs have positive length. -/
lemma one_le_xLength (k : ℤ) : 1 ≤ C.xLength i k :=
  Int.one_le_abs (sub_ne_zero.2 (C.x_succ_ne i k))

/-- Vertical legs have positive length. -/
lemma one_le_yLength (k : ℤ) : 1 ≤ C.yLength i k :=
  Int.one_le_abs (sub_ne_zero.2 (C.y_succ_ne i k))

/-- The time at which the staircase is at the corner `k`. -/
def offset (k : ℤ) : ℤ := cumulative (fun l => C.xLength i l + C.yLength i l) k

/-- The time of the next corner. -/
lemma offset_succ (k : ℤ) :
    C.offset i (k + 1) = C.offset i k + (C.xLength i k + C.yLength i k) :=
  cumulative_succ _ k

/-- The times of the corners increase. -/
lemma strictMono_offset : StrictMono (C.offset i) :=
  strictMono_int_of_lt_succ fun k => by
    have := C.offset_succ i k; have := C.one_le_xLength i k; have := C.one_le_yLength i k
    omega

/-- The time of the first corner is zero. -/
lemma offset_zero : C.offset i 0 = 0 := by simp [offset, cumulative]

/-- The total time of a component. -/
def steps : ℤ := C.offset i C.period

/-- A component takes at least two steps. -/
lemma two_le_steps : 2 ≤ C.steps i := by
  have h2 := C.two_le
  have h := (C.strictMono_offset i).monotone (show (1 : ℤ) ≤ C.period by omega)
  have h' := C.offset_succ i 0
  rw [zero_add, C.offset_zero, zero_add] at h'
  have := C.one_le_xLength i 0; have := C.one_le_yLength i 0
  unfold steps
  omega

/-- Horizontal lengths repeat. -/
lemma xLength_period (k : ℤ) : C.xLength i (k + C.period) = C.xLength i k := by
  rw [xLength, show k + C.period + 1 = k + 1 + C.period by ring, C.x_period, C.x_period, xLength]
  ring_nf

/-- Vertical lengths repeat. -/
lemma yLength_period (k : ℤ) : C.yLength i (k + C.period) = C.yLength i k := by
  rw [yLength, show k + C.period + 1 = k + 1 + C.period by ring, C.y_period, C.y_period, yLength]
  ring_nf

/-- The times of the corners repeat. -/
lemma offset_period (k : ℤ) : C.offset i (k + C.period) = C.offset i k + C.steps i := by
  induction k using Int.induction_on with
  | zero => simp [C.offset_zero, steps]
  | succ j hj =>
    rw [show (j : ℤ) + 1 + C.period = j + C.period + 1 by ring, C.offset_succ, C.offset_succ,
      C.xLength_period, C.yLength_period, hj]
    ring
  | pred j hj =>
    have h1 := C.offset_succ i (-j - 1 + C.period)
    have h2 := C.offset_succ i (-j - 1)
    rw [C.xLength_period, C.yLength_period,
      show -(j : ℤ) - 1 + C.period + 1 = -j + C.period by ring] at h1
    rw [show -(j : ℤ) - 1 + 1 = -j by ring] at h2
    omega

/-- The times of the corners grow at least as fast as the corners. -/
lemma le_offset (k : ℤ) : (0 ≤ k → k ≤ C.offset i k) ∧ (k ≤ 0 → C.offset i k ≤ k) := by
  induction k using Int.induction_on with
  | zero => simp [C.offset_zero]
  | succ j hj =>
    have := C.offset_succ i j; have := C.one_le_xLength i j; have := C.one_le_yLength i j
    constructor
    · intro _; have := hj.1 (by omega); omega
    · intro h; omega
  | pred j hj =>
    have := C.offset_succ i (-j - 1); have := C.one_le_xLength i (-j - 1)
    have := C.one_le_yLength i (-j - 1)
    rw [show -(j : ℤ) - 1 + 1 = -j by ring] at *
    constructor
    · intro h; omega
    · intro _; have := hj.2 (by omega); omega

/-- Every time lies after a last corner. -/
lemma exists_leg (t : ℤ) : ∃ k, C.offset i k ≤ t ∧ t < C.offset i (k + 1) := by
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd (P := fun k => C.offset i k ≤ t)
    ⟨max 0 t, fun k hk => by
      by_contra h
      push Not at h
      have := (C.le_offset i k).1 (by omega)
      omega⟩
    ⟨min 0 t, ((C.le_offset i _).2 (min_le_left _ _)).trans (min_le_right _ _)⟩
  refine ⟨k, hk, ?_⟩
  by_contra h
  push Not at h
  have := hmax (k + 1) h
  omega

/-- The last corner before a time. -/
noncomputable def leg (t : ℤ) : ℤ := (C.exists_leg i t).choose

/-- The time lies on its leg. -/
lemma offset_leg (t : ℤ) : C.offset i (C.leg i t) ≤ t ∧ t < C.offset i (C.leg i t + 1) :=
  (C.exists_leg i t).choose_spec

/-- The last corner is determined by the time. -/
lemma leg_eq {t k : ℤ} (h : C.offset i k ≤ t) (h' : t < C.offset i (k + 1)) : C.leg i t = k := by
  obtain ⟨a, b⟩ := C.offset_leg i t
  have h1 : C.leg i t < k + 1 := (C.strictMono_offset i).lt_iff_lt.1 (a.trans_lt h')
  have h2 : k < C.leg i t + 1 := (C.strictMono_offset i).lt_iff_lt.1 (h.trans_lt b)
  omega

/-- The point at the time `r` after the corner `k`. -/
def legPoint (k r : ℤ) : ℤ × ℤ :=
  (C.x i k + (C.x i (k + 1) - C.x i k).sign * min r (C.xLength i k),
    C.y i k + (C.y i (k + 1) - C.y i k).sign * max 0 (r - C.xLength i k))

/-- The staircase of a component. -/
noncomputable def path (t : ℤ) : ℤ × ℤ :=
  C.legPoint i (C.leg i t) (t - C.offset i (C.leg i t))

/-- The staircase at the times of one leg, both ends included. -/
lemma path_eq {t k : ℤ} (h : C.offset i k ≤ t) (h' : t ≤ C.offset i (k + 1)) :
    C.path i t = C.legPoint i k (t - C.offset i k) := by
  rcases lt_or_eq_of_le h' with h' | rfl
  · rw [path, C.leg_eq i h h']
  · have hs := C.strictMono_offset i (show k + 1 < k + 1 + 1 by omega)
    rw [path, C.leg_eq i le_rfl hs, sub_self, C.offset_succ, add_sub_cancel_left]
    have := C.one_le_xLength i (k + 1); have := C.one_le_yLength i k
    simp only [legPoint]
    rw [min_eq_left (by omega : 0 ≤ C.xLength i (k + 1)), max_eq_left (by omega),
      min_eq_right (by omega : C.xLength i k ≤ C.xLength i k + C.yLength i k),
      max_eq_right (by omega)]
    simp only [mul_zero, add_zero, add_sub_cancel_left, xLength, yLength, Int.sign_mul_abs]
    simp

/-- The staircase repeats up to turns. -/
lemma path_add_steps (t : ℤ) :
    C.path i (t + C.steps i) = C.path i t + ((C.shift i).1 * N, (C.shift i).2 * N) := by
  obtain ⟨a, b⟩ := C.offset_leg i t
  have hp := C.offset_period i (C.leg i t)
  have hq := C.offset_period i (C.leg i t + 1)
  rw [show C.leg i t + 1 + (C.period : ℤ) = C.leg i t + C.period + 1 by ring] at hq
  rw [C.path_eq i (k := C.leg i t + C.period) (by omega) (by omega), hp,
    show t + C.steps i - (C.offset i (C.leg i t) + C.steps i) = t - C.offset i (C.leg i t) by ring,
    path]
  simp only [legPoint, C.xLength_period,
    show C.leg i t + C.period + 1 = C.leg i t + 1 + C.period by ring, C.x_period, C.y_period]
  simp only [add_sub_add_right_eq_sub, Prod.mk_add_mk]
  ext <;> simp only <;> ring

/-- A step is one horizontal unit, or one vertical unit, towards the next corner. -/
lemma path_step {t k : ℤ} (h : C.offset i k ≤ t) (h' : t < C.offset i (k + 1)) :
    C.path i (t + 1) - C.path i t =
      if t < C.offset i k + C.xLength i k then ((C.x i (k + 1) - C.x i k).sign, 0)
      else (0, (C.y i (k + 1) - C.y i k).sign) := by
  rw [C.path_eq i h h'.le, C.path_eq i (k := k) (by omega) (by omega)]
  simp only [legPoint]
  split_ifs with hh
  · rw [min_eq_left (by omega : t + 1 - C.offset i k ≤ C.xLength i k),
      min_eq_left (by omega : t - C.offset i k ≤ C.xLength i k), max_eq_left (by omega),
      max_eq_left (by omega)]
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
  · rw [min_eq_right (by omega : C.xLength i k ≤ t + 1 - C.offset i k),
      min_eq_right (by omega : C.xLength i k ≤ t - C.offset i k), max_eq_right (by omega),
      max_eq_right (by omega)]
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

/-- The step after a time. -/
noncomputable def step (t : ℤ) : ℤ × ℤ := C.path i (t + 1) - C.path i t

/-- A step moves one coordinate by one. -/
lemma step_unit (t : ℤ) :
    ((C.step i t).2 = 0 ∧ ((C.step i t).1 = 1 ∨ (C.step i t).1 = -1)) ∨
      ((C.step i t).1 = 0 ∧ ((C.step i t).2 = 1 ∨ (C.step i t).2 = -1)) := by
  obtain ⟨a, b⟩ := C.offset_leg i t
  rw [step, C.path_step i a b]
  split_ifs
  · refine .inl ⟨rfl, ?_⟩
    rcases lt_or_gt_of_ne (C.x_succ_ne i (C.leg i t)) with h | h
    · exact .inr (Int.sign_eq_neg_one_of_neg (by omega))
    · exact .inl (Int.sign_eq_one_of_pos (by omega))
  · refine .inr ⟨rfl, ?_⟩
    rcases lt_or_gt_of_ne (C.y_succ_ne i (C.leg i t)) with h | h
    · exact .inr (Int.sign_eq_neg_one_of_neg (by omega))
    · exact .inl (Int.sign_eq_one_of_pos (by omega))

/-- Between two corners a staircase does not leave the rectangle that they span. -/
lemma path_mem_box {t k : ℤ} (h : C.offset i k ≤ t) (h' : t ≤ C.offset i (k + 1)) :
    ((C.path i t).1 ∈ Set.uIcc (C.x i k) (C.x i (k + 1))) ∧
      (C.path i t).2 ∈ Set.uIcc (C.y i k) (C.y i (k + 1)) := by
  have hs := C.offset_succ i k
  rw [C.path_eq i h h']
  simp only [legPoint]
  have hb : max 0 (t - C.offset i k - C.xLength i k) ≤ C.yLength i k := by
    have := C.one_le_yLength i k; omega
  have ha : min (t - C.offset i k) (C.xLength i k) ≤ C.xLength i k := min_le_right _ _
  have ha0 : 0 ≤ min (t - C.offset i k) (C.xLength i k) := by
    have := C.one_le_xLength i k; omega
  have key : ∀ u v r : ℤ, 0 ≤ r → r ≤ |v - u| → u + (v - u).sign * r ∈ Set.uIcc u v := by
    intro u v r h0 hr
    rcases lt_trichotomy u v with hl | rfl | hl
    · rw [Int.sign_eq_one_of_pos (by omega), Set.uIcc_of_le hl.le, Set.mem_Icc]
      rw [abs_of_pos (by omega)] at hr
      omega
    · simp
    · rw [Int.sign_eq_neg_one_of_neg (by omega), Set.uIcc_of_ge hl.le, Set.mem_Icc]
      rw [abs_of_neg (by omega)] at hr
      omega
  exact ⟨key _ _ _ ha0 ha, key _ _ _ (le_max_left _ _) hb⟩

/-- Congruence of lattice points of the torus. -/
def Congruent (N : ℕ) (p q : ℤ × ℤ) : Prop := (N : ℤ) ∣ p.1 - q.1 ∧ (N : ℤ) ∣ p.2 - q.2

/-- Passing a time horizontally: the steps before and after are horizontal. -/
def IsHorizontalPass (t : ℤ) : Prop := (C.step i (t - 1)).2 = 0 ∧ (C.step i t).2 = 0

/-- Passing a time vertically: the steps before and after are vertical. -/
def IsVerticalPass (t : ℤ) : Prop := (C.step i (t - 1)).1 = 0 ∧ (C.step i t).1 = 0

/-- A time is on the row of the corner before it, on the column of a corner, or both; if it is
only on a row or only on a column, it passes horizontally or vertically. -/
lemma position (t : ℤ) :
    ∃ k r : ℤ, t = C.offset i k + r ∧ 0 ≤ r ∧ r < C.xLength i k + C.yLength i k ∧
      C.path i t = C.legPoint i k r ∧
      ((0 < r ∧ r < C.xLength i k → C.IsHorizontalPass i t) ∧
        (C.xLength i k < r → C.IsVerticalPass i t)) := by
  obtain ⟨a, b⟩ := C.offset_leg i t
  set k := C.leg i t
  have hs := C.offset_succ i k
  refine ⟨k, t - C.offset i k, by ring, by omega, by omega, rfl, fun hr => ?_, fun hr => ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [step, C.path_step i (k := k) (by omega) (by omega), if_pos (by omega)]
    · rw [step, C.path_step i a b, if_pos (by omega)]
  · refine ⟨?_, ?_⟩
    · have := C.one_le_xLength i k
      rw [step, C.path_step i (k := k) (by omega) (by omega), if_neg (by omega)]
    · rw [step, C.path_step i a b, if_neg (by omega)]

/-- Two visits of a lattice point are the same up to whole periods, or one passes it horizontally
and the other vertically. -/
theorem eq_or_pass_of_congruent {j : Fin n} {t u : ℤ}
    (h : Congruent N (C.path i t) (C.path j u)) :
    (i = j ∧ C.steps i ∣ t - u) ∨ (C.IsHorizontalPass i t ∧ C.IsVerticalPass j u) ∨
      (C.IsVerticalPass i t ∧ C.IsHorizontalPass j u) := by
  obtain ⟨k, r, rfl, hr0, hr, hp, hH, hV⟩ := C.position i t
  obtain ⟨l, s, rfl, hs0, hs, hq, hH', hV'⟩ := C.position j u
  rw [hp, hq] at h
  obtain ⟨h1, h2⟩ := h
  simp only [legPoint] at h1 h2
  have hax := C.x_short i k
  have hby := C.y_short i k
  have hcx := C.x_short j l
  have hdy := C.y_short j l
  have a1 := C.one_le_xLength i k
  have c1 := C.one_le_xLength j l
  have dvd_small : ∀ z : ℤ, (N : ℤ) ∣ z → |z| < N → z = 0 := fun z hd hl =>
    Int.eq_zero_of_abs_lt_dvd hd hl
  have sgn : ∀ {z : ℤ}, z ≠ 0 → ∀ w : ℤ, z.sign * w = 0 → w = 0 := fun hz w hw =>
    (mul_eq_zero.1 hw).resolve_left fun e => hz (Int.sign_eq_zero_iff_zero.1 e)
  have abs_sgn : ∀ {z : ℤ}, z ≠ 0 → ∀ w : ℤ, |z.sign * w| = |w| := fun hz w => by
    rw [abs_mul]
    rcases lt_or_gt_of_ne hz with e | e
    · simp [Int.sign_eq_neg_one_of_neg e]
    · simp [Int.sign_eq_one_of_pos e]
  -- both visits in one leg up to whole periods
  have same : i = j → (C.period : ℤ) ∣ k - l → r ≤ C.xLength i k ∧ s ≤ C.xLength j l ∨
      C.xLength i k ≤ r ∧ C.xLength j l ≤ s →
      i = j ∧ C.steps i ∣ C.offset i k + r - (C.offset j l + s) := by
    rintro rfl ⟨q, hq⟩ hside
    have hshift : ∀ (f : ℤ → ℤ) (c : ℤ), (∀ m, f (m + C.period) = f m + c) →
        f k = f l + q * c := fun f c hf => by
      rw [show k = l + (C.period : ℤ) * q by linear_combination hq, add_mul_period hf]
    have e1 := hshift (C.x i) _ (C.x_period i)
    have e2 := hshift (C.y i) _ (C.y_period i)
    have e3 := hshift (C.offset i) _ (C.offset_period i)
    have ea : C.xLength i k = C.xLength i l := by
      simpa using hshift (C.xLength i) 0 (fun m => by simp [C.xLength_period])
    have dx : C.x i (k + 1) - C.x i k = C.x i (l + 1) - C.x i l := by
      simpa using hshift (fun m => C.x i (m + 1) - C.x i m) 0 fun m => by
        rw [show m + (C.period : ℤ) + 1 = m + 1 + C.period by ring, C.x_period, C.x_period]; ring
    have dy : C.y i (k + 1) - C.y i k = C.y i (l + 1) - C.y i l := by
      simpa using hshift (fun m => C.y i (m + 1) - C.y i m) 0 fun m => by
        rw [show m + (C.period : ℤ) + 1 = m + 1 + C.period by ring, C.y_period, C.y_period]; ring
    refine ⟨rfl, q, ?_⟩
    suffices r = s by rw [e3, this]; ring
    rcases hside with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · rw [min_eq_left p1, min_eq_left p2, dx, e1] at h1
      have hz : (N : ℤ) ∣ (C.x i (l + 1) - C.x i l).sign * (r - s) := by
        rw [show (C.x i (l + 1) - C.x i l).sign * (r - s) =
          (C.x i l + q * ((C.shift i).1 * N) + (C.x i (l + 1) - C.x i l).sign * r -
            (C.x i l + (C.x i (l + 1) - C.x i l).sign * s)) - q * (C.shift i).1 * N by ring]
        exact dvd_sub h1 (dvd_mul_left _ _)
      have hne := sub_ne_zero.2 (C.x_succ_ne i l)
      have := sgn hne _ (dvd_small _ hz (by
        rw [abs_sgn hne, abs_lt]; have : C.xLength i l < N := C.x_short i l; omega))
      omega
    · rw [max_eq_right (by omega), max_eq_right (by omega), dy, e2, ← ea] at h2
      have hz : (N : ℤ) ∣ (C.y i (l + 1) - C.y i l).sign * (r - s) := by
        rw [show (C.y i (l + 1) - C.y i l).sign * (r - s) =
          (C.y i l + q * ((C.shift i).2 * N) +
            (C.y i (l + 1) - C.y i l).sign * (r - C.xLength i k) -
            (C.y i l + (C.y i (l + 1) - C.y i l).sign * (s - C.xLength i k))) -
              q * (C.shift i).2 * N by ring]
        exact dvd_sub h2 (dvd_mul_left _ _)
      have hne := sub_ne_zero.2 (C.y_succ_ne i l)
      have eb : C.yLength i k = C.yLength i l := by simp only [yLength, dy]
      have hbl : C.yLength i l < N := C.y_short i l
      have := sgn hne _ (dvd_small _ hz (by rw [abs_sgn hne, abs_lt]; omega))
      omega
  -- a visit in the interior of a vertical leg, or at its lower end, is off all corners of it
  have never : ∀ {i j : Fin n} {k l s : ℤ}, C.xLength j l ≤ s →
      s < C.xLength j l + C.yLength j l → (N : ℤ) ∣ C.x i k - C.x j (l + 1) →
      (N : ℤ) ∣ C.y i k - (C.y j l + (C.y j (l + 1) - C.y j l).sign * (s - C.xLength j l)) →
      False := by
    intro i j k l s p1 p2 d1 d2
    obtain ⟨rfl, q, hq⟩ := C.x_distinct i j k (l + 1) d1
    have d3 : (N : ℤ) ∣ C.y i k - C.y i (l + 1) := by
      rw [show k = l + 1 + (C.period : ℤ) * q by linear_combination hq,
        add_mul_period (C.y_period i)]
      exact ⟨q * (C.shift i).2, by ring⟩
    have d4 := dvd_sub d2 d3
    have hne := sub_ne_zero.2 (C.y_succ_ne i l)
    have hsy : (C.y i (l + 1) - C.y i l).sign * C.yLength i l = C.y i (l + 1) - C.y i l :=
      Int.sign_mul_abs _
    rw [show C.y i k - (C.y i l + (C.y i (l + 1) - C.y i l).sign * (s - C.xLength i l)) -
      (C.y i k - C.y i (l + 1)) = (C.y i (l + 1) - C.y i l).sign *
        (C.xLength i l + C.yLength i l - s) by linear_combination -hsy] at d4
    have hbl : C.yLength i l < N := C.y_short i l
    have := sgn hne _ (dvd_small _ d4 (by rw [abs_sgn hne, abs_lt]; omega))
    omega
  by_cases hrr : r ≤ C.xLength i k <;> by_cases hss : s ≤ C.xLength j l
  · rw [max_eq_left (by omega), max_eq_left (by omega)] at h2
    simp only [mul_zero, add_zero] at h2
    obtain ⟨e, hd⟩ := C.y_distinct i j k l h2
    exact .inl (same e hd (.inl ⟨hrr, hss⟩))
  · have hsx : (C.x j (l + 1) - C.x j l).sign * C.xLength j l = C.x j (l + 1) - C.x j l :=
      Int.sign_mul_abs _
    rw [max_eq_left (by omega), max_eq_right (by omega)] at h2
    rw [min_eq_right (by omega : C.xLength j l ≤ s), hsx, add_sub_cancel] at h1
    simp only [mul_zero, add_zero] at h2
    rcases lt_trichotomy r (C.xLength i k) with hlt | heq | hgt
    · rcases eq_or_lt_of_le hr0 with h0 | hpos
      · subst h0
        rw [min_eq_left (by omega)] at h1
        simp only [mul_zero, add_zero] at h1
        exact (never (by omega) hs h1 h2).elim
      · exact .inr (.inl ⟨hH ⟨hpos, hlt⟩, hV' (by omega)⟩)
    · subst heq
      rw [min_eq_right le_rfl, show C.x i k + (C.x i (k + 1) - C.x i k).sign * C.xLength i k =
        C.x i (k + 1) by rw [show C.xLength i k = |C.x i (k + 1) - C.x i k| from rfl,
          Int.sign_mul_abs]; ring] at h1
      obtain ⟨e, hd⟩ := C.x_distinct i j (k + 1) (l + 1) h1
      exact .inl (same e (by simpa using hd) (.inr ⟨le_rfl, by omega⟩))
    · omega
  · have hsx : (C.x i (k + 1) - C.x i k).sign * C.xLength i k = C.x i (k + 1) - C.x i k :=
      Int.sign_mul_abs _
    rw [max_eq_right (by omega), max_eq_left (by omega)] at h2
    rw [min_eq_right (by omega : C.xLength i k ≤ r), hsx, add_sub_cancel] at h1
    simp only [mul_zero, add_zero] at h2
    rcases lt_trichotomy s (C.xLength j l) with hlt | heq | hgt
    · rcases eq_or_lt_of_le hs0 with h0 | hpos
      · subst h0
        rw [min_eq_left (by omega)] at h1
        simp only [mul_zero, add_zero] at h1
        exact (never (by omega) hr ((dvd_sub_comm).1 h1) ((dvd_sub_comm).1 h2)).elim
      · exact .inr (.inr ⟨hV (by omega), hH' ⟨hpos, hlt⟩⟩)
    · subst heq
      rw [min_eq_right le_rfl, show C.x j l + (C.x j (l + 1) - C.x j l).sign * C.xLength j l =
        C.x j (l + 1) by rw [show C.xLength j l = |C.x j (l + 1) - C.x j l| from rfl,
          Int.sign_mul_abs]; ring] at h1
      obtain ⟨e, hd⟩ := C.x_distinct i j (k + 1) (l + 1) h1
      exact .inl (same e (by simpa using hd) (.inr ⟨by omega, le_rfl⟩))
    · omega
  · have hsx : ∀ i k, C.x i k + (C.x i (k + 1) - C.x i k).sign * C.xLength i k = C.x i (k + 1) :=
      fun i k => by
        rw [show C.xLength i k = |C.x i (k + 1) - C.x i k| from rfl, Int.sign_mul_abs]; ring
    rw [min_eq_right (by omega : C.xLength i k ≤ r), min_eq_right (by omega : C.xLength j l ≤ s),
      hsx, hsx] at h1
    obtain ⟨e, hd⟩ := C.x_distinct i j (k + 1) (l + 1) h1
    exact .inl (same e (by simpa using hd) (.inr ⟨by omega, by omega⟩))

end Corners

end Canon.Skein.Torus.Lattice
