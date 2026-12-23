/-
Increasing profiles of the line through given windows.
-/
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Profiles

A placement puts the integers `0, 2, 4, …` at given places of the interval `(-1/2, 1/2)` with
given slopes.  Its profile is an increasing diffeomorphism of the line which is affine with these
values and slopes on windows about these integers and the identity far out.

## Main definitions

* `BordismPresentation.ModularFunctor.Placement`, `Placement.profile`, `Placement.profileHomeo`.

## Main results

* `BordismPresentation.ModularFunctor.Placement.profile_eq_line`,
  `Placement.profile_eq_line_pair`.
-/

open scoped ContDiff
open Set RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- Places of `n` points on the interval `(-1/2, 1/2)` with slopes, and where to pass from the
window of one point to that of the next. -/
structure Placement (n : ℕ) where
  /-- The places. -/
  pos : ℕ → ℝ
  /-- The slopes. -/
  slope : ℕ → ℝ
  /-- The beginnings of the passages. -/
  cut : ℕ → ℝ
  pos_mem : ∀ i < n, pos i ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
  slope_mem : ∀ i < n, slope i ∈ Ioc (0 : ℝ) (1 / 2)
  gap : ∀ i, i + 1 < n → 2 * slope i ≤ pos (i + 1) - pos i ∧
    2 * slope (i + 1) ≤ pos (i + 1) - pos i
  cut_mem : ∀ i, i + 1 < n → cut i ∈ Icc (2 * (i : ℝ) + 3 / 5) (2 * (i : ℝ) + 1)

/-- Passing from one increasing affine function to a larger one keeps a function increasing. -/
theorem deriv_glue_pos {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x)
    {a c d p s p' s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (hac : a < c) (hcd : c < d)
    (hga : ∀ x, a ≤ x → g x = p + s * x)
    (hle : ∀ x ∈ Icc c d, p + s * x ≤ p' + s' * x) (x : ℝ) :
    0 < deriv (fun x => g x + smoothStep c d x * ((p' + s' * x) - (p + s * x))) x := by
  have hst := contDiff_smoothStep c d
  have hline : ∀ p s : ℝ, HasDerivAt (fun x : ℝ => p + s * x) s x := fun p s => by
    simpa using ((hasDerivAt_id x).const_mul s).const_add p
  have h := (hg.differentiable (by simp) x).hasDerivAt.add
    ((hst.differentiable (by simp) x).hasDerivAt.mul ((hline p' s').sub (hline p s)))
  rw [show (fun x => g x + smoothStep c d x * ((p' + s' * x) - (p + s * x))) =
    fun x => g x + smoothStep c d x * (((fun x => p' + s' * x) x) - ((fun x => p + s * x) x))
    from rfl]
  refine lt_of_lt_of_eq ?_ h.deriv.symm
  rcases lt_or_ge x c with hx | hx
  · rw [smoothStep_of_le hcd hx.le, deriv_smoothStep_of_lt hcd hx]
    simpa using hg' x
  have hgx : deriv g x = s := by
    have he : g =ᶠ[nhds x] fun x => p + s * x :=
      Filter.eventually_of_mem (Ioi_mem_nhds (show a < x by linarith))
        fun y (hy : a < y) => hga y hy.le
    rw [he.deriv_eq, (hline p s).deriv]
  have h0 := smoothStep_nonneg c d x
  have h1 := smoothStep_le_one c d x
  have h2 := deriv_smoothStep_nonneg hcd x
  have h3 : 0 ≤ deriv (smoothStep c d) x * (p' + s' * x - (p + s * x)) := by
    rcases le_or_gt x d with hxd | hxd
    · exact mul_nonneg h2 (sub_nonneg.2 (hle x ⟨hx, hxd⟩))
    · rw [deriv_smoothStep_of_gt hcd hxd, zero_mul]
  rw [hgx]
  have h4 : 0 < s + smoothStep c d x * (s' - s) := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simpa using hs
    · nlinarith
  show 0 < s + (deriv (smoothStep c d) x * (p' + s' * x - (p + s * x)) +
    smoothStep c d x * (s' - s))
  linarith

namespace Placement

variable {n : ℕ} (π : Placement n)

/-- The affine function of the window of the point `i`. -/
def line (i : ℕ) (x : ℝ) : ℝ :=
  (π.pos i - π.slope i * (2 * i)) + π.slope i * x

theorem line_eq (i : ℕ) (x : ℝ) : π.line i x = π.pos i + π.slope i * (x - 2 * i) := by
  rw [line]; ring

/-- The beginning of the window of the point `i`. -/
def windowLeft : ℕ → ℝ
  | 0 => -(3 / 2)
  | i + 1 => π.cut i + 2 / 5

/-- The profile on the left of the window after the point `i`. -/
def profileAux : ℕ → ℝ → ℝ
  | 0 => fun x => x + smoothStep (-(5 / 2)) (-(3 / 2)) x * (π.line 0 x - x)
  | i + 1 => fun x => profileAux i x +
      smoothStep (π.cut i) (π.cut i + 2 / 5) x * (π.line (i + 1) x - π.line i x)

theorem windowLeft_le {i : ℕ} (hi : i < n) : π.windowLeft i ≤ 2 * (i : ℝ) - 3 / 5 := by
  cases i with
  | zero => simp [windowLeft]; norm_num
  | succ i =>
    have := (π.cut_mem i hi).2
    simp only [windowLeft, Nat.cast_add, Nat.cast_one]
    linarith

theorem contDiff_line (i : ℕ) : ContDiff ℝ ∞ (π.line i) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

theorem contDiff_profileAux : ∀ i, ContDiff ℝ ∞ (π.profileAux i)
  | 0 => contDiff_id.add ((contDiff_smoothStep _ _).mul ((π.contDiff_line 0).sub contDiff_id))
  | i + 1 => (contDiff_profileAux i).add
      ((contDiff_smoothStep _ _).mul ((π.contDiff_line _).sub (π.contDiff_line i)))

theorem profileAux_of_ge : ∀ {i : ℕ}, i < n → ∀ {x : ℝ}, π.windowLeft i ≤ x →
    π.profileAux i x = π.line i x
  | 0, _, x, hx => by
    simp only [profileAux]
    rw [smoothStep_of_ge (show (-(5 / 2) : ℝ) < -(3 / 2) by norm_num) (show -(3 / 2) ≤ x from hx)]
    ring
  | i + 1, hi, x, hx => by
    have h1 := π.windowLeft_le (show i < n by omega)
    have h2 := (π.cut_mem i hi).1
    simp only [profileAux]
    rw [smoothStep_of_ge (show π.cut i < π.cut i + 2 / 5 by linarith)
        (show π.cut i + 2 / 5 ≤ x from hx),
      profileAux_of_ge (show i < n by omega) (show π.windowLeft i ≤ x by
        simp only [windowLeft] at hx; linarith)]
    ring

theorem profileAux_of_le : ∀ {i : ℕ}, i < n → ∀ {x : ℝ}, x ≤ -(5 / 2) → π.profileAux i x = x
  | 0, _, x, hx => by
    simp only [profileAux]
    rw [smoothStep_of_le (by norm_num) hx]
    ring
  | i + 1, hi, x, hx => by
    have h2 := (π.cut_mem i hi).1
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [profileAux]
    rw [smoothStep_of_le (by linarith) (by linarith),
      profileAux_of_le (show i < n by omega) hx]
    ring

theorem deriv_profileAux_pos : ∀ {i : ℕ}, i < n → ∀ x, 0 < deriv (π.profileAux i) x
  | 0, hi, x => by
    have h := deriv_glue_pos (g := id) contDiff_id (fun y => by simp) (a := -3) (c := -(5 / 2))
      (d := -(3 / 2)) (p := 0) (s := 1) (p' := π.pos 0 - π.slope 0 * (2 * (0 : ℕ)))
      (s' := π.slope 0) one_pos (π.slope_mem 0 hi).1 (by norm_num) (by norm_num)
      (fun y _ => by simp) (fun y hy => by
        have h1 := (π.pos_mem 0 hi).1
        have h2 := (π.slope_mem 0 hi).1
        have h3 := (π.slope_mem 0 hi).2
        simp only [Nat.cast_zero]
        nlinarith [hy.1, hy.2]) x
    simpa [profileAux, line] using h
  | i + 1, hi, x => by
    have h1 := π.windowLeft_le (show i < n by omega)
    have h2 := π.cut_mem i hi
    exact deriv_glue_pos (π.contDiff_profileAux i)
      (fun y => deriv_profileAux_pos (show i < n by omega) y)
      (a := π.windowLeft i) (c := π.cut i) (d := π.cut i + 2 / 5)
      (π.slope_mem i (by omega)).1 (π.slope_mem (i + 1) hi).1 (by linarith [h2.1]) (by linarith)
      (fun y hy => π.profileAux_of_ge (show i < n by omega) hy) (fun y hy => by
        obtain ⟨g1, g2⟩ := π.gap i hi
        have e : ((i + 1 : ℕ) : ℝ) = i + 1 := by push_cast; ring
        have a := hy.1
        have b := hy.2
        have s1 := (π.slope_mem i (show i < n by omega)).1
        have s2 := (π.slope_mem (i + 1) hi).1
        rw [e]
        nlinarith [h2.1, h2.2]) x

/-- To the left of a passage the later profiles agree. -/
theorem profileAux_eq_of_le {i : ℕ} {x : ℝ} (hx : x ≤ π.cut i) :
    ∀ {j : ℕ}, i ≤ j → j < n → π.profileAux j x = π.profileAux i x := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ j hij ih =>
    intro hj
    have hcut : π.cut i ≤ π.cut j := by
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      · have h1 := (π.cut_mem i (by omega)).2
        have h2 := (π.cut_mem j hj).1
        have h3 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        linarith
    simp only [profileAux]
    rw [smoothStep_of_le (by linarith) (hx.trans hcut), ih (by omega)]
    ring

/-- **The profile.** -/
def profile : ℝ → ℝ :=
  if n = 0 then id
  else fun x => π.profileAux (n - 1) x +
    smoothStep (2 * ((n - 1 : ℕ) : ℝ) + 3 / 2) (2 * ((n - 1 : ℕ) : ℝ) + 5 / 2) x *
      (x - π.line (n - 1) x)

/-- The end of the window of the point `i`. -/
def windowRight (i : ℕ) : ℝ :=
  if i + 1 < n then π.cut i else 2 * (i : ℝ) + 3 / 2

theorem le_windowRight {i : ℕ} (_hi : i < n) : 2 * (i : ℝ) + 3 / 5 ≤ π.windowRight i := by
  rw [windowRight]
  split_ifs with h
  · exact (π.cut_mem i h).1
  · linarith

theorem contDiff_profile : ContDiff ℝ ∞ π.profile := by
  unfold profile
  split_ifs
  · exact contDiff_id
  · exact (π.contDiff_profileAux _).add
      ((contDiff_smoothStep _ _).mul (contDiff_id.sub (π.contDiff_line _)))

theorem deriv_profile_pos (x : ℝ) : 0 < deriv π.profile x := by
  unfold profile
  split_ifs with h
  · simp
  have hn : n - 1 < n := by omega
  have h1 := π.windowLeft_le hn
  have e := deriv_glue_pos (π.contDiff_profileAux (n - 1))
    (fun y => π.deriv_profileAux_pos hn y) (a := π.windowLeft (n - 1))
    (c := 2 * ((n - 1 : ℕ) : ℝ) + 3 / 2) (d := 2 * ((n - 1 : ℕ) : ℝ) + 5 / 2) (p' := 0) (s' := 1)
    (π.slope_mem _ hn).1 one_pos (by linarith) (by linarith)
    (fun y hy => π.profileAux_of_ge hn hy) (fun y hy => by
      have a1 := (π.pos_mem _ hn).2
      have a2 := (π.slope_mem _ hn).1
      have a3 := (π.slope_mem _ hn).2
      have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [hy.1, hy.2]) x
  simpa [line] using e

theorem profile_of_le {x : ℝ} (hx : x ≤ -(5 / 2)) : π.profile x = x := by
  unfold profile
  split_ifs with h
  · rfl
  have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [π.profileAux_of_le (show n - 1 < n by omega) hx,
    smoothStep_of_le
      (show 2 * ((n - 1 : ℕ) : ℝ) + 3 / 2 < 2 * ((n - 1 : ℕ) : ℝ) + 5 / 2 by linarith)
      (show x ≤ 2 * ((n - 1 : ℕ) : ℝ) + 3 / 2 by linarith), zero_mul, add_zero]

theorem profile_of_ge {x : ℝ} (hx : 2 * (n : ℝ) + 1 / 2 ≤ x) : π.profile x = x := by
  unfold profile
  split_ifs with h
  · rfl
  have hn : n - 1 < n := by omega
  have e : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have h1 := π.windowLeft_le hn
  simp only [π.profileAux_of_ge hn (show π.windowLeft (n - 1) ≤ x by linarith),
    smoothStep_of_ge
      (show 2 * ((n - 1 : ℕ) : ℝ) + 3 / 2 < 2 * ((n - 1 : ℕ) : ℝ) + 5 / 2 by linarith)
      (show 2 * ((n - 1 : ℕ) : ℝ) + 5 / 2 ≤ x by linarith), one_mul]
  ring

theorem profile_eq_profileAux {i : ℕ} (hi : i < n) {x : ℝ} (hx : x ≤ π.windowRight i) :
    π.profile x = π.profileAux i x := by
  have hn : n ≠ 0 := by omega
  rw [profile, if_neg hn]
  have hlast : x ≤ 2 * ((n - 1 : ℕ) : ℝ) + 3 / 2 := by
    rw [windowRight] at hx
    split_ifs at hx with h
    · have h2 := (π.cut_mem i h).2
      have h3 : (i : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show i + 1 ≤ n - 1 by omega)
      linarith
    · rwa [show n - 1 = i by omega]
  simp only [smoothStep_of_le (show 2 * ((n - 1 : ℕ) : ℝ) + 3 / 2 < 2 * ((n - 1 : ℕ) : ℝ) + 5 / 2
    by linarith) hlast, zero_mul, add_zero]
  rw [windowRight] at hx
  split_ifs at hx with h
  · exact π.profileAux_eq_of_le hx (by omega) (by omega)
  · rw [show n - 1 = i by omega]

/-- **The windows.** -/
theorem profile_eq_line {i : ℕ} (hi : i < n) {x : ℝ} (hl : π.windowLeft i ≤ x)
    (hr : x ≤ π.windowRight i) : π.profile x = π.line i x := by
  rw [π.profile_eq_profileAux hi hr, π.profileAux_of_ge hi hl]

theorem profile_eq_line_of_abs {i : ℕ} (hi : i < n) {x : ℝ} (hx : |x - 2 * i| ≤ 3 / 5) :
    π.profile x = π.pos i + π.slope i * (x - 2 * i) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [π.profile_eq_line hi (by linarith [π.windowLeft_le hi])
    (by linarith [π.le_windowRight hi]), line_eq]

/-- Two neighbours at equal slopes and twice the slope apart share one window. -/
theorem profile_eq_line_pair {i : ℕ} (hi : i + 1 < n) (hs : π.slope (i + 1) = π.slope i)
    (hp : π.pos (i + 1) = π.pos i + 2 * π.slope i) {x : ℝ} (hl : π.windowLeft i ≤ x)
    (hr : x ≤ π.windowRight (i + 1)) : π.profile x = π.line i x := by
  have e : π.line (i + 1) x = π.line i x := by
    simp only [line, hs, hp]
    push_cast
    ring
  rw [π.profile_eq_profileAux hi hr]
  simp only [profileAux]
  rw [e, sub_self, mul_zero, add_zero,
    π.profileAux_of_ge (by omega) hl]

theorem strictMono_profile : StrictMono π.profile :=
  strictMono_of_deriv_pos π.deriv_profile_pos

theorem surjective_profile : Function.Surjective π.profile := by
  intro y
  set A := min y (-(5 / 2))
  set B := max y (2 * (n : ℝ) + 1 / 2)
  have hAB : A ≤ B := (min_le_left _ _).trans (le_max_left _ _)
  have hA : π.profile A = A := π.profile_of_le (min_le_right _ _)
  have hB : π.profile B = B := π.profile_of_ge (le_max_right _ _)
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hAB π.contDiff_profile.continuous.continuousOn
    (show y ∈ Icc (π.profile A) (π.profile B) by
      rw [hA, hB]; exact ⟨min_le_left _ _, le_max_left _ _⟩)
  exact ⟨x, hx⟩

/-- The profile as a homeomorphism. -/
def profileHomeo : ℝ ≃ₜ ℝ :=
  (π.strictMono_profile.orderIsoOfSurjective _ π.surjective_profile).toHomeomorph

@[simp]
theorem profileHomeo_apply (x : ℝ) : π.profileHomeo x = π.profile x :=
  rfl

end Placement

end BordismPresentation.ModularFunctor

end
