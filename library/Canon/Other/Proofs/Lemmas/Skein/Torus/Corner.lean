import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Canon.Other.Proofs.Skein.SkeinModule

/-!
# Rounded corners and periodic bumps

The hyperbola of the smoothing models is, in diagonal coordinates `s = x + y`, `d = x - y`, the
graph `d = ± cornerDist s`, which agrees with `|s|` outside a small interval. Gluing these graphs
gives a smooth zigzag `zigzag h` of period `2 * h` between `0` and `h`; periodic copies of the
bump of the crossing model give the heights of periodic strands.
-/

noncomputable section

open Real Set Filter
open scoped Topology ContDiff

namespace Canon.Skein.Torus

/-- The periodic function of period `T` that agrees with `f` on `[a, a + T)`. -/
def periodize (a : ℝ) {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) (x : ℝ) : ℝ := f (toIcoMod hT a x)

lemma periodic_periodize (a : ℝ) {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) :
    Function.Periodic (periodize a hT f) T := fun x => by
  simp [periodize, toIcoMod_add_right]

lemma periodize_of_mem (a : ℝ) {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Ico a (a + T)) : periodize a hT f x = f x := by
  rw [periodize, (toIcoMod_eq_self hT).2 hx]

/-- A periodization is smooth when the two ends fit. -/
lemma contDiff_periodize {a : ℝ} {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfit : ∀ᶠ x in 𝓝 a, f (x + T) = f x) : ContDiff ℝ ∞ (periodize a hT f) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  set n := toIcoDiv hT a x
  have hloc : periodize a hT f =ᶠ[𝓝 x] fun y => f (y - n • T) := by
    obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico hT a x
    rw [toIcoMod] at h1 h2
    have hcont : Tendsto (fun y : ℝ => y - n • T) (𝓝 x) (𝓝 (x - n • T)) :=
      (continuous_id.sub continuous_const).tendsto x
    rcases h1.eq_or_lt with he | hlt
    · have hev := hcont (he ▸ hfit.and (Ioo_mem_nhds (show a - T < a by linarith)
        (show a < a + T by linarith)))
      filter_upwards [hev] with y ⟨hy, hy1, hy2⟩
      rcases lt_or_ge (y - n • T) a with h | h
      · have := periodize_of_mem a hT f (x := y - n • T + T) ⟨by linarith, by linarith⟩
        rw [periodic_periodize, (periodic_periodize a hT f).sub_zsmul_eq n] at this
        rw [this, hy]
      · rw [← (periodic_periodize a hT f).sub_zsmul_eq n (x := y)]
        exact periodize_of_mem a hT f ⟨h, by linarith⟩
    · filter_upwards [hcont (Ioo_mem_nhds hlt h2)] with y hy
      rw [← (periodic_periodize a hT f).sub_zsmul_eq n (x := y)]
      exact periodize_of_mem a hT f ⟨hy.1.le, hy.2⟩
  exact ((hf.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq hloc

/-- The horizontal scale at which the local models are put on the torus. -/
def modelScale : ℝ := 1 / 4

lemma contDiff_bend_sq : ContDiff ℝ ∞ fun s => bend ((s / modelScale) ^ 2) := by
  unfold bend
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).div_const 16

lemma bend_sq_eq_zero {s : ℝ} (hs : 1 / 8 ≤ |s|) : bend ((s / modelScale) ^ 2) = 0 := by
  refine bend_eq_zero ?_
  rw [div_pow]
  norm_num [modelScale]
  nlinarith [abs_nonneg s, sq_abs s]

/-- The bump of the crossing model, repeated with period `T`. -/
def periodicBump {T : ℝ} (hT : 0 < T) : ℝ → ℝ :=
  periodize (-(T / 2)) hT fun s => bend ((s / modelScale) ^ 2)

lemma contDiff_periodicBump {T : ℝ} (hT : 0 < T) (h : 1 / 2 < T) :
    ContDiff ℝ ∞ (periodicBump hT) := by
  refine contDiff_periodize hT contDiff_bend_sq ?_
  filter_upwards [Ioo_mem_nhds (show -(T / 2) - 1 / 16 < -(T / 2) by norm_num)
    (show -(T / 2) < -(T / 2) + 1 / 16 by norm_num)] with x ⟨hx, hx'⟩
  rw [bend_sq_eq_zero ((show 1 / 8 ≤ x + T by linarith).trans (le_abs_self _)),
    bend_sq_eq_zero ((show 1 / 8 ≤ -x by linarith).trans (neg_le_abs _))]

lemma periodic_periodicBump {T : ℝ} (hT : 0 < T) : Function.Periodic (periodicBump hT) T :=
  periodic_periodize _ hT _

lemma periodicBump_nonneg {T : ℝ} (hT : 0 < T) (s : ℝ) : 0 ≤ periodicBump hT s := bend_nonneg _

lemma periodicBump_le {T : ℝ} (hT : 0 < T) (s : ℝ) : periodicBump hT s ≤ 1 / 16 := bend_le _

lemma periodicBump_eq_of_abs {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : |s| < T / 2) :
    periodicBump hT s = bend ((s / modelScale) ^ 2) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  exact periodize_of_mem _ hT _ ⟨h1.le, by linarith⟩

lemma periodicBump_zero {T : ℝ} (hT : 0 < T) : 0 < periodicBump hT 0 := by
  rw [periodicBump_eq_of_abs hT (by simpa using half_pos hT)]
  exact bend_pos (by norm_num)

lemma periodicBump_eq_zero {T : ℝ} (hT : 0 < T) {s : ℝ} (h : ∀ n : ℤ, 1 / 8 ≤ |s + n * T|) :
    periodicBump hT s = 0 := by
  rw [periodicBump, periodize, toIcoMod]
  refine bend_sq_eq_zero ?_
  simpa [sub_eq_add_neg] using h (-toIcoDiv hT (-(T / 2)) s)

/-- The distance from the diagonal of the rounded corner. -/
def cornerDist (s : ℝ) : ℝ := √(s ^ 2 + 4 * modelScale ^ 2 * bend ((s / modelScale) ^ 2))

lemma cornerDist_arg_pos (s : ℝ) :
    0 < s ^ 2 + 4 * modelScale ^ 2 * bend ((s / modelScale) ^ 2) := by
  have h := bend_nonneg ((s / modelScale) ^ 2)
  by_cases hs : s = 0
  · subst hs
    have := bend_pos (s := ((0 : ℝ) / modelScale) ^ 2) (by norm_num)
    norm_num [modelScale] at this ⊢
    linarith
  · positivity

lemma contDiff_cornerDist : ContDiff ℝ ∞ cornerDist :=
  ((contDiff_id.pow 2).add (contDiff_const.mul contDiff_bend_sq)).sqrt
    fun s => (cornerDist_arg_pos s).ne'

lemma cornerDist_pos (s : ℝ) : 0 < cornerDist s := Real.sqrt_pos.2 (cornerDist_arg_pos s)

lemma cornerDist_sq (s : ℝ) :
    cornerDist s ^ 2 = s ^ 2 + 4 * modelScale ^ 2 * bend ((s / modelScale) ^ 2) :=
  Real.sq_sqrt (cornerDist_arg_pos s).le

lemma cornerDist_eq_abs {s : ℝ} (hs : 1 / 8 ≤ |s|) : cornerDist s = |s| := by
  rw [cornerDist, bend_sq_eq_zero hs, mul_zero, add_zero, Real.sqrt_sq_eq_abs]

lemma cornerDist_neg (s : ℝ) : cornerDist (-s) = cornerDist s := by
  simp [cornerDist, neg_div]

lemma cornerDist_le {s : ℝ} (hs : |s| < 1 / 8) : cornerDist s < 3 / 16 := by
  rw [cornerDist, Real.sqrt_lt' (by norm_num)]
  have := bend_le ((s / modelScale) ^ 2)
  norm_num [modelScale] at this ⊢
  nlinarith [abs_nonneg s, sq_abs s]

/-- A point satisfies the hyperbola of a smoothing model, in diagonal coordinates, exactly when
its distance from the diagonal is `cornerDist`. -/
lemma abs_eq_cornerDist_iff (s d : ℝ) :
    |d| = cornerDist s ↔
      (s + d) / 2 / modelScale * ((s - d) / 2 / modelScale) = -bend ((s / modelScale) ^ 2) := by
  rw [← abs_of_pos (cornerDist_pos s), ← sq_eq_sq_iff_abs_eq_abs, cornerDist_sq]
  simp only [modelScale]
  constructor <;> intro h <;> linarith

/-- The zigzag of period `2 * h` with rounded corners, between `0` and `h`. -/
def zigzag {h : ℝ} (hh : 0 < h) : ℝ → ℝ :=
  periodize (-(h / 2)) (T := 2 * h) (by positivity)
    fun s => if s ≤ h / 2 then cornerDist s else h - cornerDist (s - h)

variable {h : ℝ} (hh : 0 < h)

lemma periodic_zigzag : Function.Periodic (zigzag hh) (2 * h) := periodic_periodize _ _ _

lemma zigzag_eq_of_mem {s : ℝ} (hs : |s| ≤ h / 2) : zigzag hh s = cornerDist s := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  rw [zigzag, periodize_of_mem _ _ _ ⟨h1, by linarith⟩, if_pos h2]

lemma zigzag_add_half (hh' : 1 < h) (s : ℝ) : zigzag hh (s + h) = h - zigzag hh s := by
  have key : ∀ x ∈ Ico (-(h / 2)) (h / 2), zigzag hh (x + h) = h - zigzag hh x := by
    rintro x ⟨h1, h2⟩
    rw [zigzag, periodize_of_mem _ _ _ (x := x) ⟨h1, by linarith⟩,
      periodize_of_mem _ _ _ (x := x + h) ⟨by linarith, by linarith⟩, if_pos h2.le]
    by_cases hx : x + h ≤ h / 2
    · have hx' : x = -(h / 2) := by linarith
      subst hx'
      rw [if_pos hx, cornerDist_eq_abs, cornerDist_eq_abs] <;>
        simp only [show -(h / 2) + h = h / 2 by ring, abs_neg, abs_of_pos (half_pos hh)] <;>
        linarith
    · rw [if_neg hx, add_sub_cancel_right]
  have hp := periodic_zigzag hh
  set n := toIcoDiv hh (-(h / 2)) s
  obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico hh (-(h / 2)) s
  set x := toIcoMod hh (-(h / 2)) s
  have hs : s = x + n * h := by
    simp [x, n, ← zsmul_eq_mul]
  have hk := key x ⟨h1, by linarith⟩
  obtain ⟨k, hk' | hk'⟩ := Int.even_or_odd' n
  · rw [hs, hk', show x + ((2 * k : ℤ) : ℝ) * h + h = x + h + k * (2 * h) by push_cast; ring,
      show x + ((2 * k : ℤ) : ℝ) * h = x + k * (2 * h) by push_cast; ring, hp.int_mul k _,
      hp.int_mul k _, hk]
  · rw [hs, hk', show x + ((2 * k + 1 : ℤ) : ℝ) * h + h = x + ((k + 1 : ℤ) : ℝ) * (2 * h) by
        push_cast; ring,
      show x + ((2 * k + 1 : ℤ) : ℝ) * h = x + h + k * (2 * h) by push_cast; ring,
      hp.int_mul (k + 1) _, hp.int_mul k _, hk]
    ring

lemma contDiff_zigzag (hh' : 1 < h) : ContDiff ℝ ∞ (zigzag hh) := by
  refine contDiff_periodize _ ?_ ?_
  · refine contDiff_iff_contDiffAt.2 fun s => ?_
    rcases lt_trichotomy s (h / 2) with hs | rfl | hs
    · refine contDiff_cornerDist.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs] with x (hx : x < h / 2)
      rw [if_pos hx.le]
    · refine contDiff_id.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show h / 2 - 1 / 4 < h / 2 by norm_num)
        (show h / 2 < h / 2 + 1 / 4 by norm_num)] with x ⟨hx, hx'⟩
      split_ifs
      · rw [cornerDist_eq_abs (by rw [abs_of_pos] <;> linarith), abs_of_pos (by linarith)]
        rfl
      · rw [cornerDist_eq_abs (by rw [abs_of_neg] <;> linarith), abs_of_neg (by linarith)]
        simp
    · refine ((contDiff_const (c := h)).sub (contDiff_cornerDist.comp
        (contDiff_id.sub (contDiff_const (c := h))))).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs] with x (hx : h / 2 < x)
      rw [if_neg hx.not_ge]
      rfl
  · filter_upwards [Ioo_mem_nhds (show -(h / 2) - 1 / 4 < -(h / 2) by norm_num)
      (show -(h / 2) < -(h / 2) + 1 / 4 by norm_num)] with x ⟨hx, hx'⟩
    rw [if_neg (by linarith), if_pos (by linarith),
      cornerDist_eq_abs (by rw [abs_of_pos] <;> linarith),
      cornerDist_eq_abs (by rw [abs_of_neg] <;> linarith), abs_of_pos (by linarith),
      abs_of_neg (by linarith)]
    ring

lemma zigzag_eq_abs (hh' : 1 < h) {s : ℝ} (h1 : 1 / 8 ≤ |s|) (h2 : |s| ≤ h - 1 / 8) :
    zigzag hh s = |s| := by
  rcases le_or_gt |s| (h / 2) with hs | hs
  · rw [zigzag_eq_of_mem hh hs, cornerDist_eq_abs h1]
  · rcases le_or_gt 0 s with h0 | h0
    · rw [abs_of_nonneg h0] at h1 h2 hs ⊢
      have := zigzag_add_half hh hh' (s - h)
      rw [sub_add_cancel] at this
      rw [this, zigzag_eq_of_mem hh (by rw [abs_of_neg] <;> linarith),
        cornerDist_eq_abs (by rw [abs_of_neg] <;> linarith), abs_of_neg (by linarith)]
      ring
    · rw [abs_of_neg h0] at h1 h2 hs ⊢
      have := zigzag_add_half hh hh' s
      rw [zigzag_eq_of_mem hh (by rw [abs_of_pos] <;> linarith),
        cornerDist_eq_abs (by rw [abs_of_pos] <;> linarith), abs_of_pos (by linarith)] at this
      linarith

lemma zigzag_mem (hh' : 1 < h) (s : ℝ) : zigzag hh s ∈ Ioo 0 h := by
  have key : ∀ x, |x| ≤ h / 2 → cornerDist x ∈ Ioo 0 h := fun x hx => by
    refine ⟨cornerDist_pos x, ?_⟩
    rcases lt_or_ge |x| (1 / 8) with h0 | h0
    · linarith [cornerDist_le h0]
    · rw [cornerDist_eq_abs h0]; linarith
  rw [zigzag, periodize]
  obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico (show (0 : ℝ) < 2 * h by positivity) (-(h / 2)) s
  split_ifs with hs
  · exact key _ (abs_le.2 ⟨h1, hs⟩)
  · obtain ⟨a, b⟩ := key (toIcoMod (show (0 : ℝ) < 2 * h by positivity) (-(h / 2)) s - h)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    constructor <;> linarith

lemma zigzag_neg (hh' : 1 < h) (s : ℝ) : zigzag hh (-s) = zigzag hh s := by
  have key : ∀ x, |x| ≤ h / 2 → zigzag hh (-x) = zigzag hh x := fun x hx => by
    rw [zigzag_eq_of_mem hh hx, zigzag_eq_of_mem hh (by rwa [abs_neg]), cornerDist_neg]
  obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico hh (-(h / 2)) s
  set x := toIcoMod hh (-(h / 2)) s
  set n := toIcoDiv hh (-(h / 2)) s
  have hs : s = x + n * h := by
    simp [x, n, ← zsmul_eq_mul]
  have hx := key x (abs_le.2 ⟨h1, by linarith⟩)
  have hp := periodic_zigzag hh
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' n
  · rw [hs, hk, show -(x + ((2 * k : ℤ) : ℝ) * h) = -x + ((-k : ℤ) : ℝ) * (2 * h) by
        push_cast; ring,
      show x + ((2 * k : ℤ) : ℝ) * h = x + k * (2 * h) by push_cast; ring, hp.int_mul (-k) _,
      hp.int_mul k _, hx]
  · rw [hs, hk, show -(x + ((2 * k + 1 : ℤ) : ℝ) * h) =
        -x + h + ((-k - 1 : ℤ) : ℝ) * (2 * h) by push_cast; ring,
      show x + ((2 * k + 1 : ℤ) : ℝ) * h = x + h + k * (2 * h) by push_cast; ring,
      hp.int_mul (-k - 1) _, hp.int_mul k _, zigzag_add_half hh hh', zigzag_add_half hh hh', hx]

end Canon.Skein.Torus
