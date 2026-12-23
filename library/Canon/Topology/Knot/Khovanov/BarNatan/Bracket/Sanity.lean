/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Analysis/Convex/GaugeRescale.lean
  Copyright (c) 2023 Yury Kudryashov. Authors: Yury Kudryashov
Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean
  Copyright (c) 2020 Sébastien Gouëzel. Authors: Sébastien Gouëzel, Yury Kudryashov
-/
import Canon.Topology.Knot.Khovanov.BarNatan.Bracket
import Canon.Algebra.Homology.HomotopyCategory.Additive
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

namespace Given_45882cbb

namespace TC

open Filter Topology Set

theorem hda_mul {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y * g y) (f' * g x + f x * g') x := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).hasDerivAt
  have e : (f x • ContinuousLinearMap.toSpanSingleton ℝ g' +
      g x • ContinuousLinearMap.toSpanSingleton ℝ f') 1 = f' * g x + f x * g' := by
    simp [ContinuousLinearMap.toSpanSingleton_apply]
    ring
  rw [e] at h
  exact h

theorem hda_exp (x : ℝ) : HasDerivAt Real.exp (Real.exp x) x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hpos : 0 < min 1 (c / Real.exp x) := lt_min one_pos (div_pos hc (Real.exp_pos x))
  filter_upwards [Metric.ball_mem_nhds x hpos] with y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have h1 : |y - x| ≤ 1 := (hy.trans_le (min_le_left _ _)).le
  have h2 : |y - x| ≤ c / Real.exp x := (hy.trans_le (min_le_right _ _)).le
  have h3 := Real.abs_exp_sub_one_sub_id_le h1
  have h4 : Real.exp y = Real.exp x * Real.exp (y - x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h5 : Real.exp y - Real.exp x - (y - x) • Real.exp x =
      Real.exp x * (Real.exp (y - x) - 1 - (y - x)) := by
    rw [h4, smul_eq_mul]; ring
  rw [h5, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos x)]
  calc Real.exp x * |Real.exp (y - x) - 1 - (y - x)|
      ≤ Real.exp x * (y - x) ^ 2 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos x).le
    _ = Real.exp x * (|y - x| * |y - x|) := by rw [← sq_abs]; ring
    _ ≤ Real.exp x * ((c / Real.exp x) * |y - x|) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos x).le
        exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    _ = c * |y - x| := by
        field_simp

theorem hda_inv {x : ℝ} (hx : x ≠ 0) : HasDerivAt (fun y : ℝ => y⁻¹) (-(x⁻¹ ^ 2)) x := by
  have h := (hasFDerivAt_inv' (𝕜 := ℝ) hx).hasDerivAt
  have e : (-((ContinuousLinearMap.mulLeftRight ℝ ℝ) x⁻¹) x⁻¹) 1 = -(x⁻¹ ^ 2) := by
    simp [ContinuousLinearMap.mulLeftRight_apply]
    ring
  rw [e] at h
  exact h

/-- The family `x ↦ x⁻ᵏ exp(-1/x)` glued with zero. -/
noncomputable def gk (k : ℕ) (x : ℝ) : ℝ := if x ≤ 0 then 0 else (x⁻¹) ^ k * Real.exp (-x⁻¹)

theorem gk_nonpos (k : ℕ) {x : ℝ} (hx : x ≤ 0) : gk k x = 0 := by simp [gk, hx]

theorem gk_pos (k : ℕ) {x : ℝ} (hx : 0 < x) : gk k x = (x⁻¹) ^ k * Real.exp (-x⁻¹) := by
  simp [gk, not_le.2 hx]

theorem gk_tendsto (k : ℕ) : Tendsto (gk k) (𝓝 0) (𝓝 0) := by
  unfold gk
  refine tendsto_const_nhds.if ?_
  simp only [not_le]
  exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_inv_nhdsGT_zero

theorem gk_hasDerivAt (k : ℕ) (x : ℝ) :
    HasDerivAt (gk k) (gk (k + 2) x - k * gk (k + 1) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [gk_nonpos _ hx.le, gk_nonpos _ hx.le, mul_zero, sub_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    exact gk_nonpos _ hy.le
  · rw [gk_nonpos _ le_rfl, gk_nonpos _ le_rfl, mul_zero, sub_zero, hasDerivAt_iff_isLittleO]
    have h0 : gk k 0 = 0 := gk_nonpos _ le_rfl
    simp only [h0, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff_tendsto (fun y hy => by rw [hy]; exact h0)]
    refine (gk_tendsto (k + 1)).congr fun y => ?_
    rcases le_or_gt y 0 with hy | hy
    · rw [gk_nonpos _ hy, gk_nonpos _ hy, zero_div]
    · rw [gk_pos _ hy, gk_pos _ hy, pow_succ]
      field_simp
  · have hinv := hda_inv hx.ne'
    have hpow := hinv.pow k
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * (- -(x⁻¹ ^ 2))) x :=
      HasDerivAt.comp (h₂ := Real.exp) x (hda_exp (-x⁻¹)) hinv.neg
    have hprod := hda_mul hpow hexp
    have hev : gk k =ᶠ[𝓝 x] fun y => ((fun y : ℝ => y⁻¹) ^ k) y * Real.exp (-y⁻¹) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      rw [gk_pos _ hy]; rfl
    refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [gk_pos _ hx, gk_pos _ hx]
    simp only [Pi.pow_apply]
    rcases k with _ | k
    · simp; ring
    · simp only [Nat.add_sub_cancel, Nat.cast_succ]
      ring

theorem gk_contDiff (n : ℕ) : ∀ k, ContDiff ℝ n (gk k) := by
  induction n with
  | zero =>
    intro k
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (gk_hasDerivAt k x).continuousAt)
  | succ n ih =>
    intro k
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (gk_hasDerivAt k x).differentiableAt, by simp, ?_⟩
    have e : fderiv ℝ (gk k) = fun x => (gk (k + 2) x - k * gk (k + 1) x) • (1 : ℝ →L[ℝ] ℝ) := by
      funext x
      rw [(gk_hasDerivAt k x).hasFDerivAt.fderiv]
      ext
      simp
    rw [e]
    exact ((ih (k + 2)).sub (contDiff_const.mul (ih (k + 1)))).smul contDiff_const

/-- `E x = exp(-1/x)` for `x > 0` and `0` for `x ≤ 0`. -/
noncomputable def E (x : ℝ) : ℝ := if x ≤ 0 then 0 else Real.exp (-x⁻¹)

theorem E_eq_gk : E = gk 0 := by
  funext x
  simp [E, gk]

theorem E_contDiff : ContDiff ℝ (⊤ : ℕ∞) E := by
  rw [E_eq_gk]
  exact contDiff_infty.2 fun n => gk_contDiff n 0

theorem E_nonpos {x : ℝ} (hx : x ≤ 0) : E x = 0 := by simp [E, hx]

theorem E_pos {x : ℝ} (hx : 0 < x) : 0 < E x := by
  simp [E, not_le.2 hx, Real.exp_pos]

theorem E_nonneg (x : ℝ) : 0 ≤ E x := by
  rcases le_or_gt x 0 with h | h
  · exact (E_nonpos h).ge
  · exact (E_pos h).le

theorem E_strictMono {x y : ℝ} (hy : 0 < y) (hxy : x < y) : E x < E y := by
  rcases le_or_gt x 0 with hx | hx
  · rw [E_nonpos hx]; exact E_pos hy
  · simp only [E, not_le.2 hx, not_le.2 hy, if_false, Real.exp_lt_exp, neg_lt_neg_iff]
    exact inv_strictAnti₀ hx hxy

theorem E_mono {x y : ℝ} (hxy : x ≤ y) : E x ≤ E y := by
  rcases hxy.eq_or_lt with h | h
  · rw [h]
  · rcases le_or_gt y 0 with hy | hy
    · rw [E_nonpos hy, E_nonpos (h.le.trans hy)]
    · exact (E_strictMono hy h).le

theorem E_hasDerivAt {x : ℝ} (hx : 0 < x) : HasDerivAt E (x⁻¹ ^ 2 * E x) x := by
  have h := gk_hasDerivAt 0 x
  rw [← E_eq_gk] at h
  refine h.congr_deriv ?_
  rw [gk_pos _ hx]
  simp [E, not_le.2 hx]

/-- A smooth step: `0` on `(-∞, 0]`, `1` on `[1, ∞)`. -/
noncomputable def T (x : ℝ) : ℝ := E x / (E x + E (1 - x))

theorem T_den_pos (x : ℝ) : 0 < E x + E (1 - x) := by
  rcases le_or_gt x 0 with h | h
  · have : 0 < E (1 - x) := E_pos (by linarith)
    linarith [E_nonneg x]
  · have : 0 < E x := E_pos h
    linarith [E_nonneg (1 - x)]

theorem T_contDiff : ContDiff ℝ (⊤ : ℕ∞) T := by
  unfold T
  refine ContDiff.div E_contDiff (E_contDiff.add (E_contDiff.comp (contDiff_const.sub contDiff_id)))
    fun x => (T_den_pos x).ne'

theorem T_nonpos {x : ℝ} (hx : x ≤ 0) : T x = 0 := by simp [T, E_nonpos hx]

theorem T_one_le {x : ℝ} (hx : 1 ≤ x) : T x = 1 := by
  have h : E (1 - x) = 0 := E_nonpos (by linarith)
  have h2 : E x ≠ 0 := (E_pos (by linarith)).ne'
  simp [T, h, h2]

theorem T_nonneg (x : ℝ) : 0 ≤ T x := div_nonneg (E_nonneg x) (T_den_pos x).le

theorem T_le_one (x : ℝ) : T x ≤ 1 := by
  unfold T
  rw [div_le_one (T_den_pos x)]
  linarith [E_nonneg (1 - x)]

theorem T_lt_one {x : ℝ} (hx : x < 1) : T x < 1 := by
  unfold T
  rw [div_lt_one (T_den_pos x)]
  linarith [E_pos (show 0 < 1 - x by linarith)]

theorem T_mono {x y : ℝ} (hxy : x ≤ y) : T x ≤ T y := by
  unfold T
  rw [div_le_div_iff₀ (T_den_pos x) (T_den_pos y)]
  have h1 := E_mono hxy
  have h2 : E (1 - y) ≤ E (1 - x) := E_mono (by linarith)
  nlinarith [E_nonneg x, E_nonneg y, E_nonneg (1 - x), E_nonneg (1 - y),
    mul_le_mul h1 h2 (E_nonneg (1 - y)) (E_nonneg y)]

theorem T_eq_half {x : ℝ} : T x = 1 / 2 ↔ x = 1 / 2 := by
  unfold T
  rw [div_eq_iff (T_den_pos x).ne']
  constructor
  · intro h
    have h1 : E x = E (1 - x) := by linarith
    rcases lt_trichotomy x (1 / 2) with hx | hx | hx
    · have h2 : 0 < 1 - x := by linarith
      have := E_strictMono h2 (show x < 1 - x by linarith)
      linarith
    · exact hx
    · have h2 : 0 < x := by linarith
      have := E_strictMono h2 (show 1 - x < x by linarith)
      linarith
  · rintro rfl
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    ring

theorem T_hasDerivAt_half : HasDerivAt T 2 (1 / 2) := by
  have hT : HasDerivAt T (deriv T (1 / 2)) (1 / 2) :=
    ((T_contDiff.differentiable (by simp)) (1 / 2)).hasDerivAt
  have hE : HasDerivAt E (((1 / 2 : ℝ))⁻¹ ^ 2 * E (1 / 2)) (1 / 2) := E_hasDerivAt (by norm_num)
  have hE' : HasDerivAt E (((1 / 2 : ℝ))⁻¹ ^ 2 * E (1 / 2)) (1 - 1 / 2) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; exact hE
  have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) (1 / 2) := (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
  have hE2 : HasDerivAt (fun y : ℝ => E (1 - y)) ((((1 / 2 : ℝ))⁻¹ ^ 2 * E (1 / 2)) * (-1)) (1 / 2) :=
    HasDerivAt.comp (1 / 2 : ℝ) hE' hsub
  have hD := hE.add hE2
  have hprod := hda_mul hT hD
  have heq : (fun y => T y * ((E + fun y : ℝ => E (1 - y)) y)) = E := by
    funext y
    simp only [T, Pi.add_apply]
    exact div_mul_cancel₀ _ (T_den_pos y).ne'
  rw [heq] at hprod
  have huniq := hprod.unique hE
  have hTh : T (1 / 2) = 1 / 2 := T_eq_half.2 rfl
  have hEpos : 0 < E (1 / 2) := E_pos (by norm_num)
  simp only [Pi.add_apply, hTh] at huniq
  have h2 : deriv T (1 / 2) = 2 := by
    have h3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h3] at huniq
    have h6 : ((1 / 2 : ℝ))⁻¹ ^ 2 = 4 := by norm_num
    rw [h6] at huniq
    have h5 : (deriv T (1 / 2) - 2) * E (1 / 2) = 0 := by linarith
    rcases mul_eq_zero.1 h5 with h7 | h7
    · linarith
    · exact absurd h7 hEpos.ne'
  rw [h2] at hT
  exact hT

end TC

namespace TC

open Filter Topology Set

/-- `m r = 2` for `r ≤ 1`, `m r = r` for `r ≥ 2`. -/
noncomputable def m (r : ℝ) : ℝ := 2 - T (r - 1) * (2 - r)

theorem m_contDiff : ContDiff ℝ (⊤ : ℕ∞) m := by
  unfold m
  exact contDiff_const.sub ((T_contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_const.sub contDiff_id))

theorem m_of_le_one {r : ℝ} (h : r ≤ 1) : m r = 2 := by
  simp [m, T_nonpos (show r - 1 ≤ 0 by linarith)]

theorem m_of_two_le {r : ℝ} (h : 2 ≤ r) : m r = r := by
  simp [m, T_one_le (show 1 ≤ r - 1 by linarith)]

theorem m_sub (r : ℝ) : m r - r = (2 - r) * (1 - T (r - 1)) := by
  unfold m; ring

theorem m_ge (r : ℝ) : r ≤ m r := by
  rcases le_or_gt r 2 with h | h
  · have := mul_nonneg (show 0 ≤ 2 - r by linarith) (show 0 ≤ 1 - T (r - 1) by linarith [T_le_one (r - 1)])
    linarith [m_sub r]
  · rw [m_of_two_le h.le]

theorem m_gt {r : ℝ} (h : r < 2) : r < m r := by
  have := mul_pos (show 0 < 2 - r by linarith)
    (show 0 < 1 - T (r - 1) by linarith [T_lt_one (show r - 1 < 1 by linarith)])
  linarith [m_sub r]

theorem m_pos (r : ℝ) : 0 < m r := by
  rcases le_or_gt r 1 with h | h
  · rw [m_of_le_one h]; norm_num
  · linarith [m_ge r]

/-- The bump profile in the variable `r`. -/
noncomputable def B (r : ℝ) : ℝ := 1 / 4 - r / (4 * m r)

theorem B_contDiff : ContDiff ℝ (⊤ : ℕ∞) B := by
  unfold B
  exact contDiff_const.sub (contDiff_id.div (contDiff_const.mul m_contDiff)
    fun r => (mul_pos (by norm_num) (m_pos r)).ne')

theorem B_eq (r : ℝ) : B r = (m r - r) / (4 * m r) := by
  unfold B
  have := (m_pos r).ne'
  field_simp

theorem B_nonneg (r : ℝ) : 0 ≤ B r := by
  rw [B_eq]
  exact div_nonneg (by linarith [m_ge r]) (by linarith [m_pos r])

theorem B_of_two_le {r : ℝ} (h : 2 ≤ r) : B r = 0 := by
  rw [B_eq, m_of_two_le h]; simp

theorem B_pos {r : ℝ} (h : r < 2) : 0 < B r := by
  rw [B_eq]
  exact div_pos (by linarith [m_gt h]) (by linarith [m_pos r])

theorem B_of_le_one {r : ℝ} (h : r ≤ 1) : B r = 1 / 4 - r / 8 := by
  unfold B; rw [m_of_le_one h]; ring

theorem B_strictAnti {r r' : ℝ} (h : r < r') (h2 : r' ≤ 2) : B r' < B r := by
  unfold B
  have hm := m_pos r
  have hm' := m_pos r'
  have key : r / (4 * m r) < r' / (4 * m r') := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    rcases lt_or_ge r 0 with hr | hr
    · rcases lt_or_ge r' 0 with hr' | hr'
      · rw [m_of_le_one (by linarith), m_of_le_one (by linarith)]; linarith
      · have h1 : r * (4 * m r') < 0 := mul_neg_of_neg_of_pos hr (by linarith)
        have h2 : 0 ≤ r' * (4 * m r) := mul_nonneg hr' (by linarith)
        linarith
    · have ht0 := T_nonneg (r - 1)
      have ht1 : T (r - 1) < 1 := T_lt_one (by linarith)
      have htt : T (r - 1) ≤ T (r' - 1) := T_mono (by linarith)
      have h3 := mul_pos (show 0 < r' - r by linarith) (show 0 < 1 - T (r - 1) by linarith)
      have h4 := mul_nonneg (show 0 ≤ T (r' - 1) - T (r - 1) by linarith)
        (mul_nonneg hr (show 0 ≤ 2 - r' by linarith))
      unfold m
      nlinarith
  linarith

theorem B_anti {r r' : ℝ} (h : r ≤ r') : B r' ≤ B r := by
  rcases le_or_gt r' 2 with h2 | h2
  · rcases h.eq_or_lt with h3 | h3
    · rw [h3]
    · exact (B_strictAnti h3 h2).le
  · rw [B_of_two_le h2.le]; exact B_nonneg r

theorem B_ge_quarter {r : ℝ} (h : 1 / 4 ≤ B r) : r ≤ 0 := by
  unfold B at h
  by_contra hr
  have hr := not_le.1 hr
  have := div_pos hr (show 0 < 4 * m r by linarith [m_pos r])
  linarith

/-- The change of variable from the height `v` to `r`. -/
noncomputable def rr (v : ℝ) : ℝ := 81 / 4 * v ^ 2 - 2

/-- The bump profile in the height variable. -/
noncomputable def β (v : ℝ) : ℝ := B (rr v)

theorem β_contDiff : ContDiff ℝ (⊤ : ℕ∞) β := by
  unfold β rr
  exact B_contDiff.comp ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)

theorem β_nonneg (v : ℝ) : 0 ≤ β v := B_nonneg _

theorem rr_mono {v v' : ℝ} (h : |v| ≤ |v'|) : rr v ≤ rr v' := by
  unfold rr
  have := sq_le_sq' (by linarith [abs_nonneg v, abs_nonneg v']) h
  rw [sq_abs, sq_abs] at this
  linarith

theorem rr_strictMono {v v' : ℝ} (h : |v| < |v'|) : rr v < rr v' := by
  unfold rr
  have := sq_lt_sq' (by linarith [abs_nonneg v, abs_nonneg v']) h
  rw [sq_abs, sq_abs] at this
  linarith

theorem rr_two_le {v : ℝ} (h : 4 / 9 ≤ |v|) : 2 ≤ rr v := by
  unfold rr
  have := sq_le_sq' (by linarith [abs_nonneg v]) h
  rw [sq_abs] at this
  linarith

theorem rr_lt_two {v : ℝ} (h : |v| < 4 / 9) : rr v < 2 := by
  unfold rr
  have := sq_lt_sq' (by linarith [abs_nonneg v]) h
  rw [sq_abs] at this
  linarith

theorem β_eq_zero {v : ℝ} (h : 4 / 9 ≤ |v|) : β v = 0 := B_of_two_le (rr_two_le h)

theorem β_pos {v : ℝ} (h : |v| < 4 / 9) : 0 < β v := B_pos (rr_lt_two h)

theorem β_explicit {v : ℝ} (h : rr v ≤ 1) : β v = 1 / 2 - 81 / 32 * v ^ 2 := by
  unfold β; rw [B_of_le_one h]; unfold rr; ring

theorem β_zero : β 0 = 1 / 2 := by
  rw [β_explicit (by unfold rr; norm_num)]; norm_num

theorem β_anti {v v' : ℝ} (h : |v| ≤ |v'|) : β v' ≤ β v := B_anti (rr_mono h)

theorem β_inj {v v' : ℝ} (h : |v| ≤ 4 / 9) (h' : |v'| ≤ 4 / 9) (he : β v = β v') : |v| = |v'| := by
  rcases lt_trichotomy |v| |v'| with h1 | h1 | h1
  · have := B_strictAnti (rr_strictMono h1) (by
      rcases h'.eq_or_lt with h2 | h2
      · unfold rr; rw [← sq_abs, h2]; norm_num
      · exact (rr_lt_two h2).le)
    unfold β at he; linarith
  · exact h1
  · have := B_strictAnti (rr_strictMono h1) (by
      rcases h.eq_or_lt with h2 | h2
      · unfold rr; rw [← sq_abs, h2]; norm_num
      · exact (rr_lt_two h2).le)
    unfold β at he; linarith

theorem β_neg (v : ℝ) : β (-v) = β v := by unfold β rr; simp

theorem β_abs (v : ℝ) : β |v| = β v := by unfold β rr; simp

theorem β_ge_quarter {v : ℝ} (h : 1 / 4 ≤ β v) : rr v ≤ 0 := B_ge_quarter h

theorem β_le_half (v : ℝ) : β v ≤ 1 / 2 := by
  rw [← β_zero]; exact β_anti (by simp)

/-- The local equation of a site: the curve `u² = 1/4 - τ β(v)`. -/
noncomputable def Γ (u v s : ℝ) : ℝ := u ^ 2 - 1 / 4 + s * β v

theorem Γ_bound {u v s : ℝ} (hs : 0 ≤ s) (h : Γ u v s = 0) : |u| ≤ 1 / 2 := by
  unfold Γ at h
  have := mul_nonneg hs (β_nonneg v)
  rw [show (1 / 2 : ℝ) = |1 / 2| by norm_num]
  apply sq_le_sq.1
  nlinarith

theorem Γ_zero {u v : ℝ} : Γ u v 0 = 0 ↔ u = 1 / 2 ∨ u = -(1 / 2) := by
  unfold Γ
  constructor
  · intro h
    have : (u - 1 / 2) * (u + 1 / 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> rw [h] <;> norm_num

theorem Γ_off {u v s : ℝ} (hs : 0 ≤ s) (h : 3 / 4 ≤ |u| ∨ 4 / 9 ≤ |v|) :
    Γ u v s = 0 ↔ Γ u v 0 = 0 := by
  rcases h with h | h
  · constructor
    · intro h0
      have := Γ_bound hs h0
      linarith
    · intro h0
      have := Γ_bound le_rfl h0
      linarith
  · unfold Γ
    rw [β_eq_zero h]; simp

/-- The time profile: `0` for `t ≤ 1/3`, `1` for `t ≥ 2/3`. -/
noncomputable def τ (t : ℝ) : ℝ := T (3 * t - 1)

theorem τ_contDiff : ContDiff ℝ (⊤ : ℕ∞) τ := by
  unfold τ
  exact T_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem τ_nonneg (t : ℝ) : 0 ≤ τ t := T_nonneg _

theorem τ_le_one (t : ℝ) : τ t ≤ 1 := T_le_one _

theorem τ_mono {t t' : ℝ} (h : t ≤ t') : τ t ≤ τ t' := T_mono (by linarith)

theorem τ_of_le {t : ℝ} (h : t ≤ 1 / 3) : τ t = 0 := T_nonpos (by linarith)

theorem τ_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : τ t = 1 := T_one_le (by linarith)

theorem τ_eq_half {t : ℝ} : τ t = 1 / 2 ↔ t = 1 / 2 := by
  unfold τ
  rw [T_eq_half]
  constructor <;> intro h <;> linarith

theorem τ_hasDerivAt_half : HasDerivAt τ 6 (1 / 2) := by
  have h1 : HasDerivAt (fun t : ℝ => 3 * t - 1) 3 (1 / 2) := by
    have := (hda_mul (hasDerivAt_const (1 / 2 : ℝ) (3 : ℝ)) (hasDerivAt_id (1 / 2 : ℝ))).sub
      (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ))
    refine this.congr_deriv ?_
    simp
  have h2 : HasDerivAt T 2 (3 * (1 / 2) - 1) := by
    rw [show (3 : ℝ) * (1 / 2) - 1 = 1 / 2 by norm_num]; exact T_hasDerivAt_half
  have := HasDerivAt.comp (h₂ := T) (1 / 2 : ℝ) h2 h1
  refine this.congr_deriv ?_
  norm_num

end TC

namespace TC

open Filter Topology Set

/-- Horizontal coordinate of the cap. -/
noncomputable def U (s : ℝ) : ℝ := s / (2 * √(m (s ^ 2)))

/-- Vertical coordinate of the cap (relative to the middle of the strip). -/
noncomputable def V (s : ℝ) : ℝ := 2 / 9 * √(s ^ 2 + 2)

theorem U_den_pos (s : ℝ) : 0 < 2 * √(m (s ^ 2)) :=
  mul_pos two_pos (Real.sqrt_pos.2 (m_pos _))

theorem U_contDiff : ContDiff ℝ (⊤ : ℕ∞) U := by
  unfold U
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => m (s ^ 2)) := m_contDiff.comp (contDiff_id.pow 2)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => √(m (s ^ 2))) := h1.sqrt (fun s => (m_pos _).ne')
  exact contDiff_id.div (contDiff_const.mul h2) (fun s => (U_den_pos s).ne')

theorem V_contDiff : ContDiff ℝ (⊤ : ℕ∞) V := by
  unfold V
  exact contDiff_const.mul (((contDiff_id.pow 2).add contDiff_const).sqrt
    (fun s => by positivity))

theorem V_pos (s : ℝ) : 0 < V s := by
  unfold V
  have : 0 < √(s ^ 2 + 2) := Real.sqrt_pos.2 (by positivity)
  positivity

theorem rr_V (s : ℝ) : rr (V s) = s ^ 2 := by
  unfold rr V
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem β_V (s : ℝ) : β (V s) = B (s ^ 2) := by
  unfold β; rw [rr_V]

theorem U_sq (s : ℝ) : U s ^ 2 = 1 / 4 - B (s ^ 2) := by
  unfold U B
  rw [div_pow, mul_pow, Real.sq_sqrt (m_pos _).le]
  ring

theorem Γ_cap (s e : ℝ) (he : e = 1 ∨ e = -1) : Γ (U s) (e * V s) 1 = 0 := by
  unfold Γ
  have : β (e * V s) = β (V s) := by
    rcases he with h | h
    · rw [h, one_mul]
    · rw [h, neg_one_mul, β_neg]
  rw [this, β_V, U_sq]
  ring

theorem V_le_half {s : ℝ} (h : s ^ 2 ≤ 49 / 16) : V s ≤ 1 / 2 := by
  unfold V
  have : √(s ^ 2 + 2) ≤ 9 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  linarith

theorem V_lt_half {s : ℝ} (h : s ^ 2 < 49 / 16) : V s < 1 / 2 := by
  unfold V
  have : √(s ^ 2 + 2) < 9 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  linarith

theorem V_end {s : ℝ} (h : s ^ 2 = 49 / 16) : V s = 1 / 2 := by
  unfold V
  rw [h, show (49 / 16 : ℝ) + 2 = (9 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem V_inj {s s' : ℝ} (h : V s = V s') : s ^ 2 = s' ^ 2 := by
  rw [← rr_V s, ← rr_V s', h]

theorem U_neg (s : ℝ) : U (-s) = -U s := by
  unfold U
  rw [neg_sq, neg_div]

theorem U_eq_zero {s : ℝ} (h : U s = 0) : s = 0 := by
  unfold U at h
  rcases div_eq_zero_iff.1 h with h1 | h1
  · exact h1
  · exact absurd h1 (U_den_pos s).ne'

theorem U_nonneg {s : ℝ} (h : 0 ≤ s) : 0 ≤ U s := div_nonneg h (U_den_pos s).le

theorem U_nonpos {s : ℝ} (h : s ≤ 0) : U s ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (U_den_pos s).le

theorem U_abs_le (s : ℝ) : |U s| ≤ 1 / 2 := by
  rw [show (1 / 2 : ℝ) = |1 / 2| by norm_num]
  apply sq_le_sq.1
  rw [U_sq]
  linarith [B_nonneg (s ^ 2)]

theorem U_of_pos {s : ℝ} (hs : 0 < s) (h : 2 ≤ s ^ 2) : U s = 1 / 2 := by
  unfold U
  rw [m_of_two_le h, Real.sqrt_sq hs.le]
  field_simp

theorem U_of_neg {s : ℝ} (hs : s < 0) (h : 2 ≤ s ^ 2) : U s = -(1 / 2) := by
  have := U_of_pos (s := -s) (by linarith) (by rw [neg_sq]; exact h)
  rw [U_neg] at this
  linarith

theorem UV_inj {s s' : ℝ} (hU : U s = U s') (hV : V s = V s') : s = s' := by
  have h := V_inj hV
  have h2 : (s - s') * (s + s') = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · have h4 : s = -s' := by linarith
    rw [h4, U_neg] at hU
    have h5 : U s' = 0 := by linarith
    have h6 := U_eq_zero h5
    rw [h4, h6]; simp

theorem V_hasDerivAt (s : ℝ) : HasDerivAt V (2 / 9 * (s / √(s ^ 2 + 2))) s := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + 2) (2 * s) s := by
    have := (hasDerivAt_pow 2 s).add_const 2
    simpa using this
  have h2 := h1.sqrt (by positivity)
  have h3 := hda_mul (hasDerivAt_const s (2 / 9 : ℝ)) h2
  have : V = fun y => 2 / 9 * √(y ^ 2 + 2) := rfl
  rw [this]
  refine h3.congr_deriv ?_
  have : (0 : ℝ) < √(s ^ 2 + 2) := Real.sqrt_pos.2 (by positivity)
  field_simp
  ring

theorem U_hasDerivAt_zero : HasDerivAt U (2 * √2)⁻¹ 0 := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => m (s ^ 2)) := m_contDiff.comp (contDiff_id.pow 2)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => √(m (s ^ 2))) := h1.sqrt (fun s => (m_pos _).ne')
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (2 * √(m (s ^ 2)))⁻¹) :=
    (contDiff_const.mul h2).inv (fun s => (U_den_pos s).ne')
  have hq := ((h3.differentiable (by simp)) 0).hasDerivAt
  have hp := hda_mul (hasDerivAt_id (0 : ℝ)) hq
  have : U = fun y => id y * (2 * √(m (y ^ 2)))⁻¹ := by
    funext y; simp [U, div_eq_mul_inv]
  rw [this]
  refine hp.congr_deriv ?_
  have hm : m 0 = 2 := m_of_le_one (by norm_num)
  simp [hm]

/-- The sign attached to a Boolean. -/
noncomputable def sg (k : Bool) : ℝ := if k then 1 else -1

theorem sg_true : sg true = 1 := by simp [sg]
theorem sg_false : sg false = -1 := by simp [sg]

theorem sg_cases (k : Bool) : sg k = 1 ∨ sg k = -1 := by
  cases k
  · right; exact sg_false
  · left; exact sg_true

theorem sg_inj {k k' : Bool} (h : sg k = sg k') : k = k' := by
  cases k <;> cases k' <;> simp [sg] at h ⊢ <;> linarith

/-- The affine reparametrisation of the cap parameter. -/
noncomputable def Aff (σ : ℝ) : ℝ := 7 / 4 * (2 * σ - 1)

theorem Aff_hasDerivAt (σ : ℝ) : HasDerivAt Aff (7 / 2) σ := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 σ :=
    (hda_mul (hasDerivAt_const σ (2 : ℝ)) (hasDerivAt_id' σ)).congr_deriv (by simp)
  have h2 : HasDerivAt (fun y : ℝ => 2 * y - 1) 2 σ := h1.sub_const 1
  have h3 := hda_mul (hasDerivAt_const σ (7 / 4 : ℝ)) h2
  have : Aff = fun y => 7 / 4 * (2 * y - 1) := rfl
  rw [this]
  exact h3.congr_deriv (by norm_num)

theorem Aff_contDiff : ContDiff ℝ (⊤ : ℕ∞) Aff := by
  unfold Aff
  exact contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem Aff_sq_le {σ : ℝ} (h : σ ∈ Icc (0 : ℝ) 1) : Aff σ ^ 2 ≤ 49 / 16 := by
  unfold Aff
  obtain ⟨h0, h1⟩ := h
  nlinarith

theorem Aff_sq_lt {σ : ℝ} (h : σ ∈ Ioo (0 : ℝ) 1) : Aff σ ^ 2 < 49 / 16 := by
  unfold Aff
  obtain ⟨h0, h1⟩ := h
  nlinarith

/-- The two arcs of a site in local coordinates (`u = x - centre`, `y`).
State `false`: two vertical lines. State `true`: a cup and a cap. -/
noncomputable def γ : Bool → Bool → ℝ → ℝ × ℝ
  | true, k, σ => (U (Aff σ), 1 / 2 + sg k * V (Aff σ))
  | false, k, σ => (sg k / 2, σ)

theorem γ_contDiff (st k : Bool) : ContDiff ℝ (⊤ : ℕ∞) (γ st k) := by
  cases st
  · exact contDiff_const.prodMk contDiff_id
  · exact (U_contDiff.comp Aff_contDiff).prodMk
      (contDiff_const.add (contDiff_const.mul (V_contDiff.comp Aff_contDiff)))

theorem γ_immersion (st k : Bool) (σ : ℝ) :
    deriv (fun s => (γ st k s).1) σ ≠ 0 ∨ deriv (fun s => (γ st k s).2) σ ≠ 0 := by
  cases st
  · right
    have : (fun s => (γ false k s).2) = id := rfl
    rw [this, (hasDerivAt_id σ).deriv]
    exact one_ne_zero
  · by_cases hσ : σ = 1 / 2
    · left
      have h0 : Aff σ = 0 := by rw [hσ]; unfold Aff; norm_num
      have hU : HasDerivAt U (2 * √2)⁻¹ (Aff σ) := by rw [h0]; exact U_hasDerivAt_zero
      have := HasDerivAt.comp (h₂ := U) σ hU (Aff_hasDerivAt σ)
      have e : (fun s => (γ true k s).1) = U ∘ Aff := rfl
      rw [e, this.deriv]
      have : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
      positivity
    · right
      have hA : Aff σ ≠ 0 := by
        unfold Aff
        intro h
        apply hσ
        linarith
      have hV := HasDerivAt.comp (h₂ := V) σ (V_hasDerivAt (Aff σ)) (Aff_hasDerivAt σ)
      have h2 := (hda_mul (hasDerivAt_const σ (sg k)) hV).const_add (1 / 2)
      have e : (fun s => (γ true k s).2) = fun s => 1 / 2 + sg k * (V ∘ Aff) s := rfl
      rw [e, h2.deriv]
      have hs : (0 : ℝ) < √(Aff σ ^ 2 + 2) := Real.sqrt_pos.2 (by positivity)
      have hsg : sg k ≠ 0 := by rcases sg_cases k with h | h <;> rw [h] <;> norm_num
      simp only [zero_mul, zero_add]
      have : Aff σ / √(Aff σ ^ 2 + 2) ≠ 0 := div_ne_zero hA hs.ne'
      positivity

theorem γ_inj (st : Bool) {k k' : Bool} {σ σ' : ℝ} (h : γ st k σ = γ st k' σ') :
    k = k' ∧ σ = σ' := by
  cases st
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [γ] at h1 h2
    exact ⟨sg_inj (by linarith), h2⟩
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [γ] at h1 h2
    have hV := V_pos (Aff σ)
    have hV' := V_pos (Aff σ')
    have hk : k = k' := by
      rcases sg_cases k with hk | hk <;> rcases sg_cases k' with hk' | hk'
      · exact sg_inj (hk.trans hk'.symm)
      · rw [hk, hk'] at h2; linarith
      · rw [hk, hk'] at h2; linarith
      · exact sg_inj (hk.trans hk'.symm)
    refine ⟨hk, ?_⟩
    subst hk
    have hVV : V (Aff σ) = V (Aff σ') := by
      rcases sg_cases k with hk | hk <;> rw [hk] at h2 <;> linarith
    have := UV_inj h1 hVV
    unfold Aff at this
    linarith

theorem γ_mem (st k : Bool) {σ : ℝ} (h : σ ∈ Ioo (0 : ℝ) 1) : (γ st k σ).2 ∈ Ioo (0 : ℝ) 1 := by
  cases st
  · exact h
  · have h1 := V_lt_half (Aff_sq_lt h)
    have h2 := V_pos (Aff σ)
    simp only [γ, mem_Ioo]
    rcases sg_cases k with hk | hk <;> rw [hk] <;> constructor <;> linarith

theorem γ_abs_le (st k : Bool) (σ : ℝ) : |(γ st k σ).1| ≤ 1 / 2 := by
  cases st
  · simp only [γ]
    rcases sg_cases k with hk | hk <;> rw [hk] <;> norm_num
  · exact U_abs_le _

theorem γ_false_zero (k : Bool) : γ false k 0 = (sg k / 2, 0) := rfl
theorem γ_false_one (k : Bool) : γ false k 1 = (sg k / 2, 1) := rfl

theorem γ_true_zero (k : Bool) : γ true k 0 = (-(1 / 2), 1 / 2 + sg k / 2) := by
  have hA : Aff 0 = -(7 / 4) := by unfold Aff; norm_num
  simp only [γ, hA]
  rw [U_of_neg (by norm_num) (by norm_num), V_end (by norm_num)]
  ring_nf

theorem γ_true_one (k : Bool) : γ true k 1 = (1 / 2, 1 / 2 + sg k / 2) := by
  have hA : Aff 1 = 7 / 4 := by unfold Aff; norm_num
  simp only [γ, hA]
  rw [U_of_pos (by norm_num) (by norm_num), V_end (by norm_num)]
  ring_nf

theorem γ_vertical (st k : Bool) : ∃ ε > (0 : ℝ), ∀ s ∈ Icc 0 ε,
    (γ st k s).1 = (γ st k 0).1 ∧ (γ st k (1 - s)).1 = (γ st k 1).1 := by
  cases st
  · exact ⟨1, one_pos, fun s _ => ⟨rfl, rfl⟩⟩
  · refine ⟨1 / 20, by norm_num, fun s hs => ?_⟩
    obtain ⟨hs0, hs1⟩ := hs
    rw [γ_true_zero, γ_true_one]
    simp only [γ]
    constructor
    · apply U_of_neg
      · unfold Aff; linarith
      · unfold Aff; nlinarith
    · apply U_of_pos
      · unfold Aff; linarith
      · unfold Aff; nlinarith

end TC

namespace TC

open Filter Topology Set

theorem γ_image (st : Bool) : (⋃ k, γ st k '' Icc (0 : ℝ) 1) =
    {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧ Γ p.1 (p.2 - 1 / 2) (if st then 1 else 0) = 0} := by
  ext ⟨u, y⟩
  simp only [mem_iUnion, mem_image, mem_ofPred_eq]
  cases st
  · simp only [Bool.false_eq_true, if_false, Γ_zero]
    constructor
    · rintro ⟨k, σ, hσ, h⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [γ] at h1 h2
      rw [← h2]
      refine ⟨hσ, ?_⟩
      rcases sg_cases k with hk | hk <;> rw [hk] at h1
      · left; linarith
      · right; linarith
    · rintro ⟨hy, h | h⟩
      · exact ⟨true, y, hy, by simp [γ, sg_true, h]⟩
      · exact ⟨false, y, hy, by simp [γ, sg_false, h]; ring⟩
  · simp only [if_true]
    constructor
    · rintro ⟨k, σ, hσ, h⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [γ] at h1 h2
      have hV := V_pos (Aff σ)
      have hV2 := V_le_half (Aff_sq_le hσ)
      have hy : y - 1 / 2 = sg k * V (Aff σ) := by linarith
      rw [← h1, hy]
      refine ⟨?_, Γ_cap _ _ (sg_cases k)⟩
      rw [← h2]
      rcases sg_cases k with hk | hk <;> rw [hk] <;> constructor <;> linarith
    · rintro ⟨hy, hΓ⟩
      obtain ⟨hy0, hy1⟩ := hy
      have hu2 : u ^ 2 = rr (y - 1 / 2) / (4 * m (rr (y - 1 / 2))) := by
        unfold Γ β B at hΓ
        linarith
      have hmpos := m_pos (rr (y - 1 / 2))
      have hr0 : 0 ≤ rr (y - 1 / 2) := by
        by_contra hneg
        have hneg := not_le.1 hneg
        have := div_neg_of_neg_of_pos hneg (show 0 < 4 * m (rr (y - 1 / 2)) by linarith)
        nlinarith [sq_nonneg u]
      have hr1 : rr (y - 1 / 2) ≤ 49 / 16 := by
        unfold rr
        nlinarith
      have hv0 : y - 1 / 2 ≠ 0 := by
        intro h0
        rw [h0] at hr0
        unfold rr at hr0
        norm_num at hr0
      obtain ⟨a, ha2, hau⟩ : ∃ a : ℝ, a ^ 2 = rr (y - 1 / 2) ∧ U a = u := by
        have hUsq : ∀ a : ℝ, a ^ 2 = rr (y - 1 / 2) → U a ^ 2 = u ^ 2 := by
          intro a ha
          rw [U_sq, hu2]
          unfold B
          rw [ha]
          ring
        rcases le_or_gt 0 u with hu | hu
        · refine ⟨√(rr (y - 1 / 2)), Real.sq_sqrt hr0, ?_⟩
          have h3 := hUsq _ (Real.sq_sqrt hr0)
          have h4 := U_nonneg (Real.sqrt_nonneg (rr (y - 1 / 2)))
          nlinarith
        · refine ⟨-√(rr (y - 1 / 2)), by rw [neg_sq]; exact Real.sq_sqrt hr0, ?_⟩
          have h3 := hUsq (-√(rr (y - 1 / 2))) (by rw [neg_sq]; exact Real.sq_sqrt hr0)
          have h4 := U_nonpos (show -√(rr (y - 1 / 2)) ≤ 0 by
            linarith [Real.sqrt_nonneg (rr (y - 1 / 2))])
          nlinarith
      have hVa : V a = |y - 1 / 2| := by
        unfold V
        rw [ha2]
        have : rr (y - 1 / 2) + 2 = (9 / 2 * (y - 1 / 2)) ^ 2 := by unfold rr; ring
        rw [this, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 2)]
        ring
      have haA : Aff ((a * (4 / 7) + 1) / 2) = a := by unfold Aff; ring
      have ha3 : a ^ 2 ≤ 49 / 16 := by rw [ha2]; exact hr1
      have ha4 : -(7 / 4) ≤ a ∧ a ≤ 7 / 4 := by
        constructor <;> nlinarith
      refine ⟨decide (0 < y - 1 / 2), (a * (4 / 7) + 1) / 2, ⟨by linarith [ha4.1], by linarith [ha4.2]⟩, ?_⟩
      simp only [γ, haA, hau, hVa]
      rcases lt_or_gt_of_ne hv0 with hneg | hpos
      · have : decide (0 < y - 1 / 2) = false := by simp; linarith
        rw [this, sg_false, abs_of_neg hneg]
        ext <;> simp
      · have : decide (0 < y - 1 / 2) = true := by simp; linarith
        rw [this, sg_true, abs_of_pos hpos]
        ext <;> simp

theorem γ_ends (st : Bool) (p : ℝ × ℝ) : (∃ k, γ st k 0 = p ∨ γ st k 1 = p) ↔
    ∃ b₁ b₂ : Bool, p = (sg b₁ / 2, 1 / 2 + sg b₂ / 2) := by
  cases st
  · simp only [γ_false_zero, γ_false_one]
    constructor
    · rintro ⟨k, h | h⟩
      · exact ⟨k, false, by rw [← h, sg_false]; norm_num⟩
      · exact ⟨k, true, by rw [← h, sg_true]; norm_num⟩
    · rintro ⟨b₁, b₂, rfl⟩
      refine ⟨b₁, ?_⟩
      cases b₂
      · left; rw [sg_false]; norm_num
      · right; rw [sg_true]; norm_num
  · simp only [γ_true_zero, γ_true_one]
    constructor
    · rintro ⟨k, h | h⟩
      · exact ⟨false, k, by rw [← h, sg_false]; norm_num⟩
      · exact ⟨true, k, by rw [← h, sg_true]⟩
    · rintro ⟨b₁, b₂, rfl⟩
      refine ⟨b₂, ?_⟩
      cases b₁
      · left; rw [sg_false]; norm_num
      · right; rw [sg_true]

/-- The horizontal position of the centre of a site. -/
noncomputable def cx (j : Bool) : ℝ := if j then 7 / 2 else 3 / 2

theorem cx_true : cx true = 7 / 2 := by simp [cx]
theorem cx_false : cx false = 3 / 2 := by simp [cx]

theorem cx_sep {j j' : Bool} {u u' : ℝ} (hu : |u| ≤ 1 / 2) (hu' : |u'| ≤ 1 / 2)
    (h : cx j + u = cx j' + u') : j = j' := by
  rw [abs_le] at hu hu'
  cases j <;> cases j' <;> simp only [cx_true, cx_false] at h <;> first | rfl | (exfalso; linarith)

/-- The global arcs: two per site. -/
noncomputable def garc (st : Bool → Bool) (jk : Bool × Bool) (σ : ℝ) : ℝ × ℝ :=
  (cx jk.1 + (γ (st jk.1) jk.2 σ).1, (γ (st jk.1) jk.2 σ).2)

theorem garc_contDiff (st : Bool → Bool) (jk : Bool × Bool) :
    ContDiff ℝ (⊤ : ℕ∞) (garc st jk) := by
  unfold garc
  exact (contDiff_const.add (contDiff_fst.comp (γ_contDiff _ _))).prodMk
    (contDiff_snd.comp (γ_contDiff _ _))

theorem garc_immersion (st : Bool → Bool) (jk : Bool × Bool) (σ : ℝ) :
    deriv (fun s => (garc st jk s).1) σ ≠ 0 ∨ deriv (fun s => (garc st jk s).2) σ ≠ 0 := by
  have h := γ_immersion (st jk.1) jk.2 σ
  have e1 : deriv (fun s => (garc st jk s).1) σ = deriv (fun s => (γ (st jk.1) jk.2 s).1) σ := by
    simp only [garc]
    exact deriv_const_add _
  rw [e1]
  exact h

theorem garc_inj (st : Bool → Bool) {jk jk' : Bool × Bool} {σ σ' : ℝ}
    (h : garc st jk σ = garc st jk' σ') : jk = jk' ∧ σ = σ' := by
  obtain ⟨j, k⟩ := jk
  obtain ⟨j', k'⟩ := jk'
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [garc] at h1 h2
  have hj : j = j' := cx_sep (γ_abs_le _ _ _) (γ_abs_le _ _ _) h1
  subst hj
  have h3 : γ (st j) k σ = γ (st j) k' σ' := Prod.ext (by linarith) h2
  obtain ⟨hk, hσ⟩ := γ_inj _ h3
  exact ⟨by rw [hk], hσ⟩

theorem garc_mem (st : Bool → Bool) (jk : Bool × Bool) {σ : ℝ} (h : σ ∈ Ioo (0 : ℝ) 1) :
    (garc st jk σ).2 ∈ Ioo (0 : ℝ) 1 := γ_mem _ _ h

theorem garc_vertical (st : Bool → Bool) (jk : Bool × Bool) : ∃ ε > (0 : ℝ), ∀ s ∈ Icc 0 ε,
    (garc st jk s).1 = (garc st jk 0).1 ∧ (garc st jk (1 - s)).1 = (garc st jk 1).1 := by
  obtain ⟨ε, hε, h⟩ := γ_vertical (st jk.1) jk.2
  refine ⟨ε, hε, fun s hs => ?_⟩
  obtain ⟨h1, h2⟩ := h s hs
  simp only [garc, h1, h2, and_self]

theorem marked_iff (x : ℝ × ℝ) : x ∈ FlatTangle.markedPoints 2 2 ↔
    ∃ j b₁ b₂ : Bool, x = (cx j + sg b₁ / 2, 1 / 2 + sg b₂ / 2) := by
  unfold FlatTangle.markedPoints
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
    · interval_cases k
      · exact ⟨false, false, false, by rw [cx_false, sg_false]; norm_num⟩
      · exact ⟨false, true, false, by rw [cx_false, sg_false, sg_true]; norm_num⟩
      · exact ⟨true, false, false, by rw [cx_true, sg_false]; norm_num⟩
      · exact ⟨true, true, false, by rw [cx_true, sg_false, sg_true]; norm_num⟩
    · interval_cases k
      · exact ⟨false, false, true, by rw [cx_false, sg_false, sg_true]; norm_num⟩
      · exact ⟨false, true, true, by rw [cx_false, sg_true]; norm_num⟩
      · exact ⟨true, false, true, by rw [cx_true, sg_false, sg_true]; norm_num⟩
      · exact ⟨true, true, true, by rw [cx_true, sg_true]; norm_num⟩
  · rintro ⟨j, b₁, b₂, rfl⟩
    cases j <;> cases b₁ <;> cases b₂ <;> simp only [cx_true, cx_false, sg_true, sg_false]
    · exact ⟨0, Or.inl ⟨by norm_num, by norm_num⟩⟩
    · exact ⟨0, Or.inr ⟨by norm_num, by norm_num⟩⟩
    · exact ⟨1, Or.inl ⟨by norm_num, by norm_num⟩⟩
    · exact ⟨1, Or.inr ⟨by norm_num, by norm_num⟩⟩
    · exact ⟨2, Or.inl ⟨by norm_num, by norm_num⟩⟩
    · exact ⟨2, Or.inr ⟨by norm_num, by norm_num⟩⟩
    · exact ⟨3, Or.inl ⟨by norm_num, by norm_num⟩⟩
    · exact ⟨3, Or.inr ⟨by norm_num, by norm_num⟩⟩

theorem garc_ends (st : Bool → Bool) (x : ℝ × ℝ) : x ∈ FlatTangle.markedPoints 2 2 ↔
    ∃ jk : Bool × Bool, garc st jk 0 = x ∨ garc st jk 1 = x := by
  rw [marked_iff]
  constructor
  · rintro ⟨j, b₁, b₂, rfl⟩
    obtain ⟨k, hk⟩ := (γ_ends (st j) (sg b₁ / 2, 1 / 2 + sg b₂ / 2)).2 ⟨b₁, b₂, rfl⟩
    refine ⟨(j, k), ?_⟩
    simp only [garc]
    rcases hk with hk | hk
    · left; rw [hk]
    · right; rw [hk]
  · rintro ⟨⟨j, k⟩, h⟩
    simp only [garc] at h
    obtain ⟨b₁, b₂, hb⟩ := (γ_ends (st j) (x.1 - cx j, x.2)).1 (by
      refine ⟨k, ?_⟩
      rcases h with h | h
      · left; rw [← h]; ext <;> simp
      · right; rw [← h]; ext <;> simp)
    refine ⟨j, b₁, b₂, ?_⟩
    have h1 := congrArg Prod.fst hb
    have h2 := congrArg Prod.snd hb
    simp only at h1 h2
    ext
    · simp only; linarith
    · simp only; linarith

/-- The carrier of a tangle with (real-valued) site states `θ`. -/
noncomputable def tangθ (θ : Bool → ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Icc (0 : ℝ) 1 ∧ ∃ j : Bool, Γ (p.1 - cx j) (p.2 - 1 / 2) (θ j) = 0}

theorem garc_image (st : Bool → Bool) : (⋃ jk, garc st jk '' Icc (0 : ℝ) 1) =
    tangθ (fun j => if st j then 1 else 0) := by
  ext ⟨x, y⟩
  simp only [mem_iUnion, mem_image, tangθ, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨j, k⟩, σ, hσ, h⟩
    have hmem : ((x - cx j, y) : ℝ × ℝ) ∈ ⋃ k, γ (st j) k '' Icc (0 : ℝ) 1 := by
      simp only [mem_iUnion, mem_image]
      refine ⟨k, σ, hσ, ?_⟩
      simp only [garc] at h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      exact Prod.ext (by simp only; linarith) h2
    rw [γ_image] at hmem
    exact ⟨hmem.1, j, hmem.2⟩
  · rintro ⟨hy, j, hj⟩
    have hmem : ((x - cx j, y) : ℝ × ℝ) ∈ ⋃ k, γ (st j) k '' Icc (0 : ℝ) 1 := by
      rw [γ_image]; exact ⟨hy, hj⟩
    simp only [mem_iUnion, mem_image] at hmem
    obtain ⟨k, σ, hσ, h⟩ := hmem
    refine ⟨(j, k), σ, hσ, ?_⟩
    simp only [garc, h]
    ext <;> simp

/-- An enumeration of the four arcs. -/
noncomputable def eqv : Fin 4 ≃ Bool × Bool := Fintype.equivOfCardEq (by simp)

theorem emb_ends (st : Bool → Bool) (x : ℝ × ℝ) : x ∈ FlatTangle.markedPoints 2 2 ↔
    ∃ i : Fin 4, garc st (eqv i) 0 = x ∨ garc st (eqv i) 1 = x := by
  rw [garc_ends st]
  constructor
  · rintro ⟨jk, h⟩
    exact ⟨eqv.symm jk, by simpa using h⟩
  · rintro ⟨i, h⟩
    exact ⟨eqv i, h⟩

theorem emb_arc_inj (st : Bool → Bool) (i i' : Fin 4) (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) (s' : ℝ)
    (_ : s' ∈ Icc (0 : ℝ) 1) (h : garc st (eqv i) s = garc st (eqv i') s') : i = i' ∧ s = s' := by
  obtain ⟨h1, h2⟩ := garc_inj st h
  exact ⟨eqv.injective h1, h2⟩

/-- The parametrised flat tangle with Boolean site states `st`. -/
noncomputable def emb (st : Bool → Bool) : FlatTangleEmbedding 2 2 where
  nA := 4
  nL := 0
  arc := fun i => garc st (eqv i)
  loop := fun j => j.elim0
  smooth_arc := fun i => garc_contDiff st (eqv i)
  smooth_loop := fun j => j.elim0
  periodic := fun j => j.elim0
  immersion_arc := fun i s _ => garc_immersion st (eqv i) s
  immersion_loop := fun j => j.elim0
  arc_inj := emb_arc_inj st
  loop_inj := fun j => j.elim0
  arc_ne_loop := fun _ j => j.elim0
  arc_mem := fun i _ hs => garc_mem st (eqv i) hs
  loop_mem := fun j => j.elim0
  ends := emb_ends st
  vertical := fun i => garc_vertical st (eqv i)

theorem emb_image (st : Bool → Bool) :
    (emb st).image = tangθ (fun j => if st j then 1 else 0) := by
  rw [← garc_image]
  unfold FlatTangleEmbedding.image
  have h1 : (⋃ j : Fin (emb st).nL, range ((emb st).loop j)) = ∅ := by
    ext p
    simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
    intro j
    exact j.elim0
  rw [h1, union_empty]
  exact eqv.surjective.iUnion_comp (fun jk => garc st jk '' Icc (0 : ℝ) 1)

/-- The state of the sites for a vertex `L` of the cube. -/
noncomputable def σL (L : Finset Bool) (j : Bool) : ℝ := if j ∈ L then 1 else 0

theorem isFlatTangle_tang (L : Finset Bool) : IsFlatTangle 2 2 (tangθ (σL L)) := by
  refine ⟨emb (fun j => decide (j ∈ L)), ?_⟩
  rw [emb_image]
  congr 1
  funext j
  simp [σL]

end TC

namespace TC

open Filter Topology Set Metric Bornology

section Gauge

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The gauge rescale map. -/
noncomputable def gRescale (s t : Set E) (x : E) : E := (gauge s x / gauge t x) • x

theorem gRescale_def (s t : Set E) (x : E) :
    gRescale s t x = (gauge s x / gauge t x) • x :=
  rfl

theorem gRescale_zero (s t : Set E) : gRescale s t 0 = 0 := smul_zero _

theorem gRescale_smul (s t : Set E) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    gRescale s t (c • x) = c • gRescale s t x := by
  simp only [gRescale, gauge_smul_of_nonneg hc, smul_smul, smul_eq_mul]
  rw [mul_div_mul_comm, mul_right_comm, div_self_mul_self]

theorem gauge_gRescale' (s : Set E) {t : Set E} {x : E} (hx : gauge t x ≠ 0) :
    gauge t (gRescale s t x) = gauge s x := by
  rw [gRescale, gauge_smul_of_nonneg (div_nonneg (gauge_nonneg _) (gauge_nonneg _)),
    smul_eq_mul, div_mul_cancel₀ _ hx]

theorem gauge_gRescale_le (s t : Set E) (x : E) :
    gauge t (gRescale s t x) ≤ gauge s x := by
  by_cases hx : gauge t x = 0
  · simp [gRescale, hx, gauge_nonneg]
  · exact (gauge_gRescale' s hx).le

variable [TopologicalSpace E]

section
variable [T1Space E]

theorem gRescale_self_apply {s : Set E} (hsa : Absorbent ℝ s) (hsb : IsVonNBounded ℝ s)
    (x : E) : gRescale s s x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [gRescale_zero]
  rw [gRescale, div_self, one_smul]
  exact ((gauge_pos hsa hsb).2 hx).ne'

theorem gauge_gRescale (s : Set E) {t : Set E} (hta : Absorbent ℝ t) (htb : IsVonNBounded ℝ t)
    (x : E) : gauge t (gRescale s t x) = gauge s x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [gRescale_zero]
  · exact gauge_gRescale' s ((gauge_pos hta htb).2 hx).ne'

theorem gRescale_gRescale {s t u : Set E} (hta : Absorbent ℝ t) (htb : IsVonNBounded ℝ t)
    (x : E) : gRescale t u (gRescale s t x) = gRescale s u x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [gRescale_zero]
  rw [gRescale_def s t x, gRescale_smul, gRescale, gRescale, smul_smul,
    div_mul_div_cancel₀]
  exacts [((gauge_pos hta htb).2 hx).ne', div_nonneg (gauge_nonneg _) (gauge_nonneg _)]

/-- `gRescale` bundled as an `Equiv`. -/
noncomputable def gRescaleEquiv (s t : Set E) (hsa : Absorbent ℝ s) (hsb : IsVonNBounded ℝ s)
    (hta : Absorbent ℝ t) (htb : IsVonNBounded ℝ t) : E ≃ E where
  toFun := gRescale s t
  invFun := gRescale t s
  left_inv x := by rw [gRescale_gRescale, gRescale_self_apply] <;> assumption
  right_inv x := by rw [gRescale_gRescale, gRescale_self_apply] <;> assumption

end

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {s t : Set E}

theorem mapsTo_gRescale_closure {s t : Set E} (hsc : Convex ℝ s) (hs₀ : s ∈ 𝓝 0)
    (htc : Convex ℝ t) (ht₀ : 0 ∈ t) (hta : Absorbent ℝ t) :
    MapsTo (gRescale s t) (closure s) (closure t) := fun _x hx ↦
  mem_closure_of_gauge_le_one htc ht₀ hta <| (gauge_gRescale_le _ _ _).trans <|
    (gauge_le_one_iff_mem_closure hsc hs₀).2 hx

variable [T1Space E]

theorem continuous_gRescale {s t : Set E} (hs : Convex ℝ s) (hs₀ : s ∈ 𝓝 0)
    (ht : Convex ℝ t) (ht₀ : t ∈ 𝓝 0) (htb : IsVonNBounded ℝ t) :
    Continuous (gRescale s t) := by
  have hta : Absorbent ℝ t := absorbent_nhds_zero ht₀
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, gRescale_zero]
    nth_rewrite 2 [← comap_gauge_nhds_zero htb ht₀]
    simp only [tendsto_comap_iff, Function.comp_def, gauge_gRescale _ hta htb]
    exact tendsto_gauge_nhds_zero hs₀
  · exact ((continuousAt_gauge hs hs₀).div (continuousAt_gauge ht ht₀)
      ((gauge_pos hta htb).2 hx).ne').smul continuousAt_id

/-- `gRescale` bundled as a `Homeomorph`. -/
noncomputable def gRescaleHomeomorph (s t : Set E)
    (hsc : Convex ℝ s) (hs₀ : s ∈ 𝓝 0) (hsb : IsVonNBounded ℝ s)
    (htc : Convex ℝ t) (ht₀ : t ∈ 𝓝 0) (htb : IsVonNBounded ℝ t) : E ≃ₜ E where
  toEquiv := gRescaleEquiv s t (absorbent_nhds_zero hs₀) hsb (absorbent_nhds_zero ht₀) htb
  continuous_toFun := continuous_gRescale hsc hs₀ htc ht₀ htb
  continuous_invFun := continuous_gRescale htc ht₀ hsc hs₀ hsb

theorem image_gRescaleHomeomorph_closure {s t : Set E}
    (hsc : Convex ℝ s) (hs₀ : s ∈ 𝓝 0) (hsb : IsVonNBounded ℝ s)
    (htc : Convex ℝ t) (ht₀ : t ∈ 𝓝 0) (htb : IsVonNBounded ℝ t) :
    gRescaleHomeomorph s t hsc hs₀ hsb htc ht₀ htb '' closure s = closure t := by
  refine Subset.antisymm (mapsTo_gRescale_closure hsc hs₀ htc
    (mem_of_mem_nhds ht₀) (absorbent_nhds_zero ht₀)).image_subset ?_
  rw [← Homeomorph.preimage_symm, ← image_subset_iff]
  exact (mapsTo_gRescale_closure htc ht₀ hsc
    (mem_of_mem_nhds hs₀) (absorbent_nhds_zero hs₀)).image_subset

end Gauge

/-- Two compact convex neighbourhoods of the origin are related by a homeomorphism of the
ambient space. -/
theorem exists_homeo_image_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s t : Set E}
    (hs : Convex ℝ s) (hs₀ : s ∈ 𝓝 0) (hsc : IsCompact s)
    (ht : Convex ℝ t) (ht₀ : t ∈ 𝓝 0) (htc : IsCompact t) : ∃ g : E ≃ₜ E, g '' s = t := by
  have hsb := NormedSpace.isVonNBounded_of_isBounded ℝ hsc.isBounded
  have htb := NormedSpace.isVonNBounded_of_isBounded ℝ htc.isBounded
  refine ⟨gRescaleHomeomorph s t hs hs₀ hsb ht ht₀ htb, ?_⟩
  have h := image_gRescaleHomeomorph_closure hs hs₀ hsb ht ht₀ htb
  rwa [hsc.isClosed.closure_eq, htc.isClosed.closure_eq] at h

/-- The image of a closed unit ball under a continuous linear equivalence is a compact convex
neighbourhood of the origin. -/
theorem ball_image_props {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (κ : F ≃L[ℝ] E) :
    Convex ℝ (κ '' closedBall (0 : F) 1) ∧ (κ '' closedBall (0 : F) 1) ∈ 𝓝 (0 : E) ∧
      IsCompact (κ '' closedBall (0 : F) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (convex_closedBall (0 : F) 1).linear_image κ.toLinearEquiv.toLinearMap
  · have := κ.toHomeomorph.isOpenMap.image_mem_nhds (closedBall_mem_nhds (0 : F) one_pos)
    simpa using this
  · exact (isCompact_closedBall (0 : F) 1).image κ.continuous

/-- The disc around the site `j`: a rectangle. -/
noncomputable def disc (j : Bool) : Set (ℝ × ℝ) :=
  Icc (cx j - 3 / 4) (cx j + 3 / 4) ×ˢ Icc ((1 : ℝ) / 2 - 4 / 9) (1 / 2 + 4 / 9)

theorem mem_disc {j : Bool} {p : ℝ × ℝ} :
    p ∈ disc j ↔ |p.1 - cx j| ≤ 3 / 4 ∧ |p.2 - 1 / 2| ≤ 4 / 9 := by
  simp only [disc, mem_prod, mem_Icc, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem mem_interior_disc {j : Bool} {p : ℝ × ℝ} :
    p ∈ interior (disc j) ↔ |p.1 - cx j| < 3 / 4 ∧ |p.2 - 1 / 2| < 4 / 9 := by
  simp only [disc, interior_prod_eq, interior_Icc, mem_prod, mem_Ioo, abs_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem mem_frontier_disc {j : Bool} {p : ℝ × ℝ} :
    p ∈ frontier (disc j) ↔ (|p.1 - cx j| ≤ 3 / 4 ∧ |p.2 - 1 / 2| = 4 / 9) ∨
      (|p.1 - cx j| = 3 / 4 ∧ |p.2 - 1 / 2| ≤ 4 / 9) := by
  have e1 : |p.2 - 1 / 2| = 4 / 9 ↔ p.2 = 1 / 2 - 4 / 9 ∨ p.2 = 1 / 2 + 4 / 9 := by
    rw [abs_eq (by norm_num)]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  have e2 : |p.1 - cx j| = 3 / 4 ↔ p.1 = cx j - 3 / 4 ∨ p.1 = cx j + 3 / 4 := by
    rw [abs_eq (by norm_num)]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  rw [e1, e2]
  simp only [disc, frontier_prod_eq, closure_Icc, mem_union, mem_prod, mem_Icc, abs_le]
  rw [frontier_Icc (show cx j - 3 / 4 ≤ cx j + 3 / 4 by linarith),
    frontier_Icc (show (1 : ℝ) / 2 - 4 / 9 ≤ 1 / 2 + 4 / 9 by norm_num)]
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨⟨by linarith, by linarith⟩, h3⟩
    · exact Or.inr ⟨h1, by linarith, by linarith⟩
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨⟨by linarith, by linarith⟩, h3⟩
    · exact Or.inr ⟨h1, by linarith, by linarith⟩

theorem disc_isClosedDisc (j : Bool) : CurveDiagram.IsClosedDisc (ℝ × ℝ) (disc j) := by
  obtain ⟨hc, hn, hk⟩ := ball_image_props Complex.equivRealProdCLM
  have ht : Convex ℝ (Icc (-(3 / 4) : ℝ) (3 / 4) ×ˢ Icc (-(4 / 9) : ℝ) (4 / 9)) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  have ht₀ : (Icc (-(3 / 4) : ℝ) (3 / 4) ×ˢ Icc (-(4 / 9) : ℝ) (4 / 9)) ∈ 𝓝 (0 : ℝ × ℝ) := by
    rw [show (0 : ℝ × ℝ) = (0, 0) from rfl]
    exact prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have htc : IsCompact (Icc (-(3 / 4) : ℝ) (3 / 4) ×ˢ Icc (-(4 / 9) : ℝ) (4 / 9)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨g, hg⟩ := exists_homeo_image_eq hc hn hk ht ht₀ htc
  refine ⟨fun z => (cx j, 1 / 2) + g (Complex.equivRealProdCLM z), ?_, ?_⟩
  · exact ((Homeomorph.addLeft ((cx j, 1 / 2) : ℝ × ℝ)).isEmbedding.comp
      (g.isEmbedding.comp Complex.equivRealProdCLM.toHomeomorph.isEmbedding)).comp
      Topology.IsEmbedding.subtypeVal
  · ext p
    constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩
      have : g (Complex.equivRealProdCLM z) ∈
          Icc (-(3 / 4) : ℝ) (3 / 4) ×ˢ Icc (-(4 / 9) : ℝ) (4 / 9) := by
        rw [← hg]
        exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simp only [mem_prod, mem_Icc] at this
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := this
      simp only [disc, mem_prod, mem_Icc, Prod.fst_add, Prod.snd_add]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · intro hp
      simp only [disc, mem_prod, mem_Icc] at hp
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
      have : (p.1 - cx j, p.2 - 1 / 2) ∈
          Icc (-(3 / 4) : ℝ) (3 / 4) ×ˢ Icc (-(4 / 9) : ℝ) (4 / 9) := by
        simp only [mem_prod, mem_Icc]
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      rw [← hg] at this
      obtain ⟨_, ⟨z, hz, rfl⟩, hq⟩ := this
      refine ⟨⟨z, hz⟩, ?_⟩
      simp only [hq]
      ext <;> simp

theorem disc_subset (j : Bool) : disc j ⊆ {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) 1} := by
  intro p hp
  simp only [disc, mem_prod, mem_Icc] at hp
  obtain ⟨_, h3, h4⟩ := hp
  exact ⟨by linarith, by linarith⟩

theorem disc_disjoint : Pairwise (Function.onFun Disjoint disc) := by
  intro j j' hjj
  rw [Function.onFun, Set.disjoint_left]
  intro p hp hp'
  simp only [disc, mem_prod, mem_Icc] at hp hp'
  obtain ⟨⟨h1, h2⟩, _⟩ := hp
  obtain ⟨⟨h1', h2'⟩, _⟩ := hp'
  cases j <;> cases j' <;> simp only [cx_true, cx_false] at h1 h2 h1' h2'
  · exact hjj rfl
  · linarith
  · linarith
  · exact hjj rfl

end TC

namespace TC

open Filter Topology Set Metric

theorem ncomp_eq_two {S : Type*} [TopologicalSpace S] {A A₁ A₂ : Set S} (f : S → ℝ)
    (hf : Continuous f) (hA : A = A₁ ∪ A₂) (h₁ : IsPreconnected A₁) (h₂ : IsPreconnected A₂)
    (a₁ a₂ : S) (ha₁ : a₁ ∈ A₁) (ha₂ : a₂ ∈ A₂) (hneg : ∀ x ∈ A₁, f x < 0)
    (hpos : ∀ x ∈ A₂, 0 < f x) : CurveDiagram.ncomp A = 2 := by
  have hA₁ : A₁ ⊆ A := hA ▸ subset_union_left
  have hA₂ : A₂ ⊆ A := hA ▸ subset_union_right
  unfold CurveDiagram.ncomp
  rw [Nat.card_eq_two_iff]
  have hne0 : ∀ x : A, f x ≠ 0 := by
    rintro ⟨x, hx⟩
    rw [hA] at hx
    rcases hx with hx | hx
    · exact (hneg x hx).ne
    · exact (hpos x hx).ne'
  have hclopen : IsClopen {x : A | f x < 0} := by
    constructor
    · have : {x : A | f x < 0} = {x : A | f x ≤ 0} := by
        ext x
        simp only [mem_ofPred_eq]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hne0 x)⟩
      rw [this]
      exact isClosed_le (hf.comp continuous_subtype_val) continuous_const
    · exact isOpen_lt (hf.comp continuous_subtype_val) continuous_const
  have hpre₁ : IsPreconnected (Subtype.val ⁻¹' A₁ : Set A) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hA₁]
    exact h₁
  have hpre₂ : IsPreconnected (Subtype.val ⁻¹' A₂ : Set A) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hA₂]
    exact h₂
  refine ⟨ConnectedComponents.mk ⟨a₁, hA₁ ha₁⟩, ConnectedComponents.mk ⟨a₂, hA₂ ha₂⟩, ?_, ?_⟩
  · intro h
    rw [ConnectedComponents.coe_eq_coe] at h
    have h2 : (⟨a₂, hA₂ ha₂⟩ : A) ∈ connectedComponent (⟨a₁, hA₁ ha₁⟩ : A) := by
      rw [h]; exact mem_connectedComponent
    have h3 := hclopen.connectedComponent_subset (x := ⟨a₁, hA₁ ha₁⟩) (hneg a₁ ha₁) h2
    have h4 := hpos a₂ ha₂
    simp only [mem_ofPred_eq] at h3
    linarith
  · rw [eq_univ_iff_forall]
    intro c
    obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    have hx' := hx
    rw [hA] at hx'
    rcases hx' with hx1 | hx2
    · left
      rw [ConnectedComponents.coe_eq_coe]
      symm
      apply connectedComponent_eq
      exact hpre₁.subset_connectedComponent (x := ⟨a₁, hA₁ ha₁⟩)
        (show (⟨a₁, hA₁ ha₁⟩ : A) ∈ Subtype.val ⁻¹' A₁ from ha₁)
        (show (⟨x, hx⟩ : A) ∈ Subtype.val ⁻¹' A₁ from hx1)
    · right
      rw [mem_singleton_iff, ConnectedComponents.coe_eq_coe]
      symm
      apply connectedComponent_eq
      exact hpre₂.subset_connectedComponent (x := ⟨a₂, hA₂ ha₂⟩)
        (show (⟨a₂, hA₂ ha₂⟩ : A) ∈ Subtype.val ⁻¹' A₂ from ha₂)
        (show (⟨x, hx⟩ : A) ∈ Subtype.val ⁻¹' A₂ from hx2)

theorem not_mem_cc {S : Type*} [TopologicalSpace S] {F : Set S} (f : S → ℝ) (hf : Continuous f)
    (hF : ∀ x ∈ F, f x ≠ 0) {p q : S} (hp : f p < 0) (hq : 0 < f q) :
    q ∉ connectedComponentIn F p := by
  intro hqc
  have hpF : p ∈ F := connectedComponentIn_nonempty_iff.1 ⟨q, hqc⟩
  have hpc : p ∈ connectedComponentIn F p := mem_connectedComponentIn hpF
  have h := isPreconnected_connectedComponentIn.intermediate_value hpc hqc hf.continuousOn
  obtain ⟨x, hx, hx0⟩ := h ⟨hp.le, hq.le⟩
  exact hF x (connectedComponentIn_subset F p hx) hx0

theorem site_unique {j j' : Bool} {x : ℝ} (h : |x - cx j| ≤ 3 / 4) (h' : |x - cx j'| ≤ 1 / 2) :
    j' = j := by
  rw [abs_le] at h h'
  cases j <;> cases j' <;> simp only [cx_true, cx_false] at h h' <;>
    first | rfl | (exfalso; linarith)

theorem tang_inter_disc {θ : Bool → ℝ} (hθ : ∀ j, 0 ≤ θ j) (j : Bool) (p : ℝ × ℝ) :
    p ∈ tangθ θ ∩ disc j ↔
      |p.2 - 1 / 2| ≤ 4 / 9 ∧ Γ (p.1 - cx j) (p.2 - 1 / 2) (θ j) = 0 := by
  constructor
  · rintro ⟨⟨_, j', hj'⟩, hd⟩
    rw [mem_disc] at hd
    have := site_unique hd.1 (Γ_bound (hθ j') hj')
    subst this
    exact ⟨hd.2, hj'⟩
  · rintro ⟨hv, hΓ⟩
    have hu := Γ_bound (hθ j) hΓ
    rw [abs_le] at hv
    refine ⟨⟨⟨by linarith, by linarith⟩, j, hΓ⟩, ?_⟩
    rw [mem_disc]
    exact ⟨by linarith, abs_le.2 hv⟩

theorem tang_off {θ θ' : Bool → ℝ} (j : Bool) (hj : 0 ≤ θ j) (hj' : 0 ≤ θ' j)
    (h : ∀ j', j' ≠ j → θ j' = θ' j') :
    tangθ θ \ interior (disc j) = tangθ θ' \ interior (disc j) := by
  have key : ∀ p : ℝ × ℝ, p ∉ interior (disc j) →
      (Γ (p.1 - cx j) (p.2 - 1 / 2) (θ j) = 0 ↔ Γ (p.1 - cx j) (p.2 - 1 / 2) (θ' j) = 0) := by
    intro p hp
    rw [mem_interior_disc, not_and_or, not_lt, not_lt] at hp
    rw [Γ_off hj hp, Γ_off hj' hp]
  ext p
  simp only [Set.mem_sdiff, tangθ, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hy, j', hΓ⟩, hp⟩
    refine ⟨⟨hy, j', ?_⟩, hp⟩
    by_cases hjj : j' = j
    · subst hjj; exact (key p hp).1 hΓ
    · rw [← h j' hjj]; exact hΓ
  · rintro ⟨⟨hy, j', hΓ⟩, hp⟩
    refine ⟨⟨hy, j', ?_⟩, hp⟩
    by_cases hjj : j' = j
    · subst hjj; exact (key p hp).2 hΓ
    · rw [h j' hjj]; exact hΓ

theorem tang_frontier {θ : Bool → ℝ} (hθ : ∀ j, 0 ≤ θ j) (j : Bool) :
    tangθ θ ∩ frontier (disc j) =
      ((({(cx j + 1 / 2, 1 / 2 + 4 / 9), (cx j + 1 / 2, 1 / 2 - 4 / 9),
        (cx j - 1 / 2, 1 / 2 + 4 / 9), (cx j - 1 / 2, 1 / 2 - 4 / 9)} : Finset (ℝ × ℝ)) :
        Set (ℝ × ℝ))) := by
  have hcl : IsClosed (disc j) := isClosed_Icc.prod isClosed_Icc
  ext ⟨x, y⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨ht, hf⟩
    have hd : (x, y) ∈ disc j := hcl.frontier_subset hf
    obtain ⟨_, hΓ⟩ := (tang_inter_disc hθ j (x, y)).1 ⟨ht, hd⟩
    have hu := Γ_bound (hθ j) hΓ
    rw [mem_frontier_disc] at hf
    simp only at hf hΓ hu
    rcases hf with ⟨_, hv⟩ | ⟨hu', _⟩
    · have hβ : β (y - 1 / 2) = 0 := β_eq_zero hv.ge
      unfold Γ at hΓ
      rw [hβ, mul_zero, add_zero] at hΓ
      have hu2 : (x - cx j - 1 / 2) * (x - cx j + 1 / 2) = 0 := by nlinarith
      rw [abs_eq (by norm_num)] at hv
      rcases mul_eq_zero.1 hu2 with h1 | h1 <;> rcases hv with h2 | h2
      · left; exact ⟨by linarith, by linarith⟩
      · right; left; exact ⟨by linarith, by linarith⟩
      · right; right; left; exact ⟨by linarith, by linarith⟩
      · right; right; right; exact ⟨by linarith, by linarith⟩
    · rw [hu'] at hu; norm_num at hu
  · intro h
    have hxy : (x - cx j = 1 / 2 ∨ x - cx j = -(1 / 2)) ∧ |y - 1 / 2| = 4 / 9 := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
        refine ⟨by norm_num, by norm_num⟩
    obtain ⟨hx, hy⟩ := hxy
    have hβ : β (y - 1 / 2) = 0 := β_eq_zero hy.ge
    have hy' := hy
    rw [abs_eq (by norm_num)] at hy'
    have hΓ : Γ (x - cx j) (y - 1 / 2) (θ j) = 0 := by
      unfold Γ
      rw [hβ]
      rcases hx with hx | hx <;> rw [hx] <;> norm_num
    constructor
    · refine ⟨⟨?_, ?_⟩, j, hΓ⟩
      · rcases hy' with h | h <;> simp only <;> linarith
      · rcases hy' with h | h <;> simp only <;> linarith
    · rw [mem_frontier_disc]
      left
      refine ⟨?_, hy⟩
      rcases hx with hx | hx <;> simp only [hx] <;> norm_num

theorem tang_frontier_ncard {θ : Bool → ℝ} (hθ : ∀ j, 0 ≤ θ j) (j : Bool) :
    (tangθ θ ∩ frontier (disc j)).ncard = 4 := by
  rw [tang_frontier hθ j, Set.ncard_coe_finset]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp only [Finset.mem_singleton, Prod.mk.injEq, not_and]
    intro _; norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> exfalso <;> linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    refine ⟨fun _ => by norm_num, fun h => ?_, fun h => ?_⟩ <;> exfalso <;> linarith

theorem V_le_of_sq_le {s : ℝ} (h : s ^ 2 ≤ 2) : V s ≤ 4 / 9 := by
  unfold V
  have : √(s ^ 2 + 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  linarith

theorem isPreconnected_param : IsPreconnected {s : ℝ | s ^ 2 ≤ 2} := by
  have : Set.OrdConnected {s : ℝ | s ^ 2 ≤ 2} := by
    constructor
    intro a ha b hb c hc
    simp only [mem_ofPred_eq] at ha hb ⊢
    obtain ⟨h1, h2⟩ := hc
    rcases le_or_gt 0 c with h0 | h0
    · nlinarith
    · nlinarith
  exact this.isPreconnected

/-- The tangle meets a disc in two arcs. -/
theorem tang_ncomp {θ : Bool → ℝ} (hθ : ∀ j, 0 ≤ θ j) (j : Bool) (hj : θ j = 0 ∨ θ j = 1) :
    CurveDiagram.ncomp (tangθ θ ∩ disc j) = 2 := by
  rcases hj with hj | hj
  ·
    refine ncomp_eq_two (fun p : ℝ × ℝ => p.1 - cx j) (continuous_fst.sub continuous_const)
      (A₁ := (fun y : ℝ => (cx j - 1 / 2, y)) '' Icc (1 / 2 - 4 / 9) (1 / 2 + 4 / 9))
      (A₂ := (fun y : ℝ => (cx j + 1 / 2, y)) '' Icc (1 / 2 - 4 / 9) (1 / 2 + 4 / 9)) ?_
      (isPreconnected_Icc.image _ (by fun_prop)) (isPreconnected_Icc.image _ (by fun_prop))
      (cx j - 1 / 2, 1 / 2) (cx j + 1 / 2, 1 / 2) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_ ?_
    · ext ⟨x, y⟩
      rw [tang_inter_disc hθ, hj, Γ_zero]
      simp only [mem_union, mem_image, mem_Icc, Prod.mk.injEq, abs_le]
      constructor
      · rintro ⟨⟨h1, h2⟩, h | h⟩
        · right; exact ⟨y, ⟨by linarith, by linarith⟩, by linarith, rfl⟩
        · left; exact ⟨y, ⟨by linarith, by linarith⟩, by linarith, rfl⟩
      · rintro (⟨y', ⟨h1, h2⟩, h3, rfl⟩ | ⟨y', ⟨h1, h2⟩, h3, rfl⟩)
        · exact ⟨⟨by linarith, by linarith⟩, Or.inr (by linarith)⟩
        · exact ⟨⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩
    · rintro _ ⟨y, _, rfl⟩
      simp only
      linarith
    · rintro _ ⟨y, _, rfl⟩
      simp only
      linarith
  ·
    refine ncomp_eq_two (fun p : ℝ × ℝ => p.2 - 1 / 2) (continuous_snd.sub continuous_const)
      (A₁ := (fun s : ℝ => (cx j + U s, 1 / 2 - V s)) '' {s : ℝ | s ^ 2 ≤ 2})
      (A₂ := (fun s : ℝ => (cx j + U s, 1 / 2 + V s)) '' {s : ℝ | s ^ 2 ≤ 2}) ?_
      (isPreconnected_param.image _ (Continuous.continuousOn (by
        have := U_contDiff.continuous
        have := V_contDiff.continuous
        fun_prop)))
      (isPreconnected_param.image _ (Continuous.continuousOn (by
        have := U_contDiff.continuous
        have := V_contDiff.continuous
        fun_prop)))
      (cx j + U 0, 1 / 2 - V 0) (cx j + U 0, 1 / 2 + V 0) ⟨0, by simp, rfl⟩ ⟨0, by simp, rfl⟩ ?_ ?_
    · ext ⟨x, y⟩
      rw [tang_inter_disc hθ, hj]
      simp only [mem_union, mem_image, mem_ofPred_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨hv, hΓ⟩
        have hv' := abs_le.1 hv
        have hmem : ((x - cx j, y) : ℝ × ℝ) ∈ ⋃ k, γ true k '' Icc (0 : ℝ) 1 := by
          rw [γ_image]
          exact ⟨⟨by linarith, by linarith⟩, by simpa using hΓ⟩
        simp only [mem_iUnion, mem_image] at hmem
        obtain ⟨k, σ, _, h⟩ := hmem
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only [γ] at h1 h2
        have hVpos := V_pos (Aff σ)
        have hs : Aff σ ^ 2 ≤ 2 := by
          have e : |y - 1 / 2| = V (Aff σ) := by
            rcases sg_cases k with hk | hk <;> rw [hk] at h2
            · rw [abs_of_pos (by linarith)]; linarith
            · rw [abs_of_neg (by linarith)]; linarith
          rw [← rr_V (Aff σ), ← e]
          unfold rr
          rw [sq_abs]
          have := sq_le_sq' (by linarith [abs_nonneg (y - 1 / 2)]) hv
          rw [sq_abs] at this
          linarith
        rcases sg_cases k with hk | hk <;> rw [hk] at h2
        · right; exact ⟨Aff σ, hs, by linarith, by linarith⟩
        · left; exact ⟨Aff σ, hs, by linarith, by linarith⟩
      · rintro (⟨s, hs, h1, h2⟩ | ⟨s, hs, h1, h2⟩)
        · have hV := V_le_of_sq_le hs
          have hVpos := V_pos s
          have e1 : x - cx j = U s := by linarith
          have e2 : y - 1 / 2 = (-1) * V s := by linarith
          rw [e1, e2]
          refine ⟨?_, Γ_cap s (-1) (Or.inr rfl)⟩
          rw [abs_le]; constructor <;> linarith
        · have hV := V_le_of_sq_le hs
          have hVpos := V_pos s
          have e1 : x - cx j = U s := by linarith
          have e2 : y - 1 / 2 = 1 * V s := by linarith
          rw [e1, e2]
          refine ⟨?_, Γ_cap s 1 (Or.inl rfl)⟩
          rw [abs_le]; constructor <;> linarith
    · rintro _ ⟨s, _, rfl⟩
      have := V_pos s
      simp only
      linarith
    · rintro _ ⟨s, _, rfl⟩
      have := V_pos s
      simp only
      linarith

/-- Changing the state of a site from `0` to `1` changes the pairing of the rim points. -/
theorem tang_pairing {θ θ' : Bool → ℝ} (hθ : ∀ j, 0 ≤ θ j) (hθ' : ∀ j, 0 ≤ θ' j) (j : Bool)
    (hj : θ j = 0) (hj' : θ' j = 1) :
    ∃ p ∈ frontier (disc j), ∃ q ∈ frontier (disc j),
      q ∈ connectedComponentIn (tangθ θ ∩ disc j) p ∧
        q ∉ connectedComponentIn (tangθ θ' ∩ disc j) p := by
  refine ⟨(cx j - 1 / 2, 1 / 2 - 4 / 9), ?_, (cx j - 1 / 2, 1 / 2 + 4 / 9), ?_, ?_, ?_⟩
  · rw [mem_frontier_disc]; left; simp only; norm_num
  · rw [mem_frontier_disc]; left; simp only; norm_num
  · have hpre : IsPreconnected ((fun y : ℝ => (cx j - 1 / 2, y)) '' Icc (1 / 2 - 4 / 9) (1 / 2 + 4 / 9)) :=
      isPreconnected_Icc.image _ (by fun_prop)
    refine hpre.subset_connectedComponentIn ⟨1 / 2 - 4 / 9, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
      ⟨1 / 2 + 4 / 9, ⟨by norm_num, by norm_num⟩, rfl⟩
    rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
    rw [tang_inter_disc hθ, hj, Γ_zero]
    simp only
    refine ⟨?_, Or.inr (by ring)⟩
    rw [abs_le]; constructor <;> linarith
  · refine not_mem_cc (fun p : ℝ × ℝ => p.2 - 1 / 2) (continuous_snd.sub continuous_const) ?_
      (by simp only; norm_num) (by simp only; norm_num)
    intro p hp h0
    rw [tang_inter_disc hθ', hj'] at hp
    obtain ⟨_, hΓ⟩ := hp
    rw [h0] at hΓ
    unfold Γ at hΓ
    rw [β_zero] at hΓ
    nlinarith [sq_nonneg (p.1 - cx j)]

end TC

namespace TC

open Filter Topology Set Metric

theorem fderiv_ne_zero_of_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → ℝ}
    {p e : F} {d : ℝ} (hg : DifferentiableAt ℝ g p)
    (hd : HasDerivAt (fun ε : ℝ => g (p + ε • e)) d 0) (hne : d ≠ 0) : fderiv ℝ g p ≠ 0 := by
  intro h0
  have hline : HasFDerivAt (fun ε : ℝ => p + (ContinuousLinearMap.toSpanSingleton ℝ e) ε)
      (ContinuousLinearMap.toSpanSingleton ℝ e) 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ e).hasFDerivAt.const_add p
  have hg' : HasFDerivAt g (fderiv ℝ g p) (p + (ContinuousLinearMap.toSpanSingleton ℝ e) 0) := by
    simpa using hg.hasFDerivAt
  have hcomp := (hg'.comp (0 : ℝ) hline).hasDerivAt
  have heq : (g ∘ fun ε : ℝ => p + (ContinuousLinearMap.toSpanSingleton ℝ e) ε) =
      fun ε : ℝ => g (p + ε • e) := by
    funext ε
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  rw [heq] at hcomp
  have := hcomp.unique hd
  rw [h0] at this
  simp at this
  exact hne this.symm

/-- The local defining function of a site with time profile `θ`. -/
noncomputable def Gf (c : ℝ) (θ : ℝ → ℝ) (q : (ℝ × ℝ) × ℝ) : ℝ :=
  Γ (q.1.1 - c) (q.1.2 - 1 / 2) (θ q.2)

theorem Gf_contDiff (c : ℝ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) :
    ContDiff ℝ (⊤ : ℕ∞) (Gf c θ) := by
  unfold Gf Γ
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ => q.1.1) := contDiff_fst.comp contDiff_fst
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ => q.1.2) := contDiff_snd.comp contDiff_fst
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ => q.2) := contDiff_snd
  exact (((h1.sub contDiff_const).pow 2).sub contDiff_const).add
    ((hθ.comp h3).mul (β_contDiff.comp (h2.sub contDiff_const)))

theorem Gf_regular (c : ℝ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθ1 : ∀ t, θ t ≤ 1)
    (hcrit : ∀ t, θ t = 1 / 2 → ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt θ d t) (p : (ℝ × ℝ) × ℝ)
    (hp : Gf c θ p = 0) : fderiv ℝ (Gf c θ) p ≠ 0 := by
  have hdiff : DifferentiableAt ℝ (Gf c θ) p := ((Gf_contDiff c hθ).differentiable (by simp)) p
  obtain ⟨⟨x, y⟩, t⟩ := p
  have hp' : (x - c) ^ 2 - 1 / 4 + θ t * β (y - 1 / 2) = 0 := hp
  by_cases hu : x - c = 0
  · have hprod : θ t * β (y - 1 / 2) = 1 / 4 := by rw [hu] at hp'; linarith
    have hβnn := β_nonneg (y - 1 / 2)
    have hθpos : 0 < θ t := by
      by_contra hneg
      have hneg := not_lt.1 hneg
      nlinarith
    by_cases hv : y - 1 / 2 = 0
    ·
      rw [hv, β_zero] at hprod
      obtain ⟨d, hd0, hd⟩ := hcrit t (by linarith)
      have h1 : HasDerivAt (fun ε : ℝ => t + ε) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add t
      have hd' : HasDerivAt θ d (t + 0) := by simpa using hd
      have h2 := HasDerivAt.comp (h₂ := θ) (0 : ℝ) hd' h1
      have h3 := ((hda_mul h2 (hasDerivAt_const (0 : ℝ) (β (y - 1 / 2)))).const_add
        ((x - c) ^ 2 - 1 / 4))
      have heq : (fun ε : ℝ => Gf c θ (((x, y), t) + ε • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)))) =
          fun ε : ℝ => (x - c) ^ 2 - 1 / 4 + (θ ∘ fun ε : ℝ => t + ε) ε * β (y - 1 / 2) := by
        funext ε
        simp [Gf, Γ]
      refine fderiv_ne_zero_of_line (e := (((0 : ℝ), (0 : ℝ)), (1 : ℝ))) hdiff (heq ▸ h3) ?_
      rw [hv, β_zero]
      simp only [mul_one, mul_zero, add_zero]
      exact mul_ne_zero hd0 (by norm_num)
    ·
      have hβq : 1 / 4 ≤ β (y - 1 / 2) := by
        have := hθ1 t
        nlinarith
      have hrr : rr (y - 1 / 2) ≤ 0 := β_ge_quarter hβq
      have hev : ∀ᶠ ε : ℝ in 𝓝 0, rr (y - 1 / 2 + ε) < 1 := by
        have hcont : Continuous fun ε : ℝ => rr (y - 1 / 2 + ε) := by unfold rr; fun_prop
        have := hcont.continuousAt.eventually (gt_mem_nhds (show rr (y - 1 / 2 + 0) < 1 by
          rw [add_zero]; linarith))
        exact this
      have h1 : HasDerivAt (fun ε : ℝ => y - 1 / 2 + ε) 1 0 :=
        (hasDerivAt_id' (0 : ℝ)).const_add (y - 1 / 2)
      have h2 := (hda_mul (hasDerivAt_const (0 : ℝ) (81 / 32 : ℝ)) (h1.pow 2)).const_sub (1 / 2)
      have h3 := (hda_mul (hasDerivAt_const (0 : ℝ) (θ t)) h2).const_add ((x - c) ^ 2 - 1 / 4)
      have heq : (fun ε : ℝ => Gf c θ (((x, y), t) + ε • (((0 : ℝ), (1 : ℝ)), (0 : ℝ)))) =ᶠ[𝓝 0]
          fun ε : ℝ => (x - c) ^ 2 - 1 / 4 + θ t *
            (1 / 2 - 81 / 32 * ((fun ε : ℝ => y - 1 / 2 + ε) ^ 2) ε) := by
        filter_upwards [hev] with ε hε
        simp only [Gf, Γ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          mul_zero, mul_one, add_zero, Pi.pow_apply]
        rw [show y + ε - 1 / 2 = y - 1 / 2 + ε by ring, β_explicit hε.le]
      refine fderiv_ne_zero_of_line (e := (((0 : ℝ), (1 : ℝ)), (0 : ℝ))) hdiff
        (h3.congr_of_eventuallyEq heq) ?_
      simp only [Pi.pow_apply, add_zero, zero_mul, zero_add, mul_one, Nat.cast_ofNat]
      have : θ t * -(81 / 32 * (2 * (y - 1 / 2) ^ (2 - 1))) = -(81 / 16) * (θ t * (y - 1 / 2)) := by
        norm_num
        ring
      rw [this]
      exact mul_ne_zero (by norm_num) (mul_ne_zero hθpos.ne' hv)
  ·
    have h1 : HasDerivAt (fun ε : ℝ => x - c + ε) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add (x - c)
    have h2 := ((h1.pow 2).sub_const (1 / 4)).add_const (θ t * β (y - 1 / 2))
    have heq : (fun ε : ℝ => Gf c θ (((x, y), t) + ε • (((1 : ℝ), (0 : ℝ)), (0 : ℝ)))) =
        fun ε : ℝ => ((fun ε : ℝ => x - c + ε) ^ 2) ε - 1 / 4 + θ t * β (y - 1 / 2) := by
      funext ε
      simp only [Gf, Γ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_zero, mul_one, add_zero, Pi.pow_apply]
      ring
    refine fderiv_ne_zero_of_line (e := (((1 : ℝ), (0 : ℝ)), (0 : ℝ))) hdiff (heq ▸ h2) ?_
    simp only [add_zero, mul_one, Nat.cast_ofNat]
    have : (2 : ℝ) * (x - c) ^ (2 - 1) = 2 * (x - c) := by norm_num
    rw [this]
    exact mul_ne_zero (by norm_num) hu

end TC

namespace TC

open Filter Topology Set Metric

/-- The carrier of a cobordism with time-dependent site states `Θ`. -/
noncomputable def cobθ (Θ : Bool → ℝ → ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1.2 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ ∃ j : Bool, Gf (cx j) (Θ j) p = 0}

theorem site_unique' {j j' : Bool} {x : ℝ} (h : |x - cx j| < 1) (h' : |x - cx j'| ≤ 1 / 2) :
    j' = j := by
  rw [abs_lt] at h
  rw [abs_le] at h'
  cases j <;> cases j' <;> simp only [cx_true, cx_false] at h h' <;>
    first | rfl | (exfalso; linarith)

theorem Gf_continuous (c : ℝ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) : Continuous (Gf c θ) :=
  (Gf_contDiff c hθ).continuous

theorem cobθ_isCompact {Θ : Bool → ℝ → ℝ} (hΘ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Θ j))
    (hΘ0 : ∀ j t, 0 ≤ Θ j t) : IsCompact (cobθ Θ) := by
  have hbox : IsCompact ((Icc (0 : ℝ) 5 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hcl : IsClosed (cobθ Θ) := by
    have h1 : IsClosed {p : (ℝ × ℝ) × ℝ | p.1.2 ∈ Icc (0 : ℝ) 1} :=
      isClosed_Icc.preimage (continuous_snd.comp continuous_fst)
    have h2 : IsClosed {p : (ℝ × ℝ) × ℝ | p.2 ∈ Icc (0 : ℝ) 1} :=
      isClosed_Icc.preimage continuous_snd
    have h3 : IsClosed {p : (ℝ × ℝ) × ℝ | ∃ j : Bool, Gf (cx j) (Θ j) p = 0} := by
      have : {p : (ℝ × ℝ) × ℝ | ∃ j : Bool, Gf (cx j) (Θ j) p = 0} =
          ⋃ j : Bool, {p | Gf (cx j) (Θ j) p = 0} := by
        ext p; simp
      rw [this]
      exact isClosed_iUnion_of_finite fun j =>
        isClosed_eq (Gf_continuous (cx j) (hΘ j)) continuous_const
    exact h1.inter (h2.inter h3)
  refine hbox.of_isClosed_subset hcl ?_
  rintro ⟨⟨x, y⟩, t⟩ ⟨hy, ht, j, hj⟩
  have hb := abs_le.1 (Γ_bound (hΘ0 j t) hj)
  simp only at hb
  refine ⟨⟨⟨?_, ?_⟩, hy⟩, ht⟩
  · cases j <;> simp only [cx_true, cx_false] at hb <;> linarith
  · cases j <;> simp only [cx_true, cx_false] at hb <;> linarith

theorem cobθ_subset (Θ : Bool → ℝ → ℝ) :
    cobθ Θ ⊆ {p : (ℝ × ℝ) × ℝ | p.1.2 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1} :=
  fun _ hp => ⟨hp.1, hp.2.1⟩

theorem cobθ_smooth {Θ : Bool → ℝ → ℝ} (hΘ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Θ j))
    (hΘ0 : ∀ j t, 0 ≤ Θ j t) (hΘ1 : ∀ j t, Θ j t ≤ 1)
    (hcrit : ∀ j t, Θ j t = 1 / 2 → ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (Θ j) d t) :
    ∀ p ∈ cobθ Θ, p.1.2 ∈ Ioo (0 : ℝ) 1 → p.2 ∈ Ioo (0 : ℝ) 1 →
      ∃ (V : Set ((ℝ × ℝ) × ℝ)) (g : (ℝ × ℝ) × ℝ → ℝ), IsOpen V ∧ p ∈ V ∧
        ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ q ∈ V, fderiv ℝ g q ≠ 0) ∧
          cobθ Θ ∩ V = {q ∈ V | g q = 0} := by
  rintro p ⟨_, _, j, hj⟩ hy ht
  have hsm := Gf_contDiff (cx j) (hΘ j)
  refine ⟨{q : (ℝ × ℝ) × ℝ | q.1.2 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 ∧ |q.1.1 - cx j| < 1} ∩
    {q | fderiv ℝ (Gf (cx j) (Θ j)) q ≠ 0}, Gf (cx j) (Θ j), ?_, ?_, hsm, fun q hq => hq.2, ?_⟩
  · refine IsOpen.inter ?_ ?_
    · have h1 : IsOpen {q : (ℝ × ℝ) × ℝ | q.1.2 ∈ Ioo (0 : ℝ) 1} :=
        isOpen_Ioo.preimage (continuous_snd.comp continuous_fst)
      have h2 : IsOpen {q : (ℝ × ℝ) × ℝ | q.2 ∈ Ioo (0 : ℝ) 1} :=
        isOpen_Ioo.preimage continuous_snd
      have h3 : IsOpen {q : (ℝ × ℝ) × ℝ | |q.1.1 - cx j| < 1} :=
        isOpen_lt (by fun_prop) continuous_const
      exact h1.inter (h2.inter h3)
    · exact isOpen_compl_singleton.preimage (hsm.continuous_fderiv (by simp))
  · refine ⟨⟨hy, ht, ?_⟩, Gf_regular (cx j) (hΘ j) (hΘ1 j) (hcrit j) p hj⟩
    have := Γ_bound (hΘ0 j p.2) hj
    linarith
  · ext q
    constructor
    · rintro ⟨⟨_, _, j', hj'⟩, hqV⟩
      refine ⟨hqV, ?_⟩
      have := site_unique' hqV.1.2.2 (Γ_bound (hΘ0 j' q.2) hj')
      subst this
      exact hj'
    · rintro ⟨hqV, hq0⟩
      exact ⟨⟨⟨hqV.1.1.1.le, hqV.1.1.2.le⟩, ⟨hqV.1.2.1.1.le, hqV.1.2.1.2.le⟩, j, hq0⟩, hqV⟩

theorem strands_iff (x : ℝ) : (∃ j : Bool, x - cx j = 1 / 2 ∨ x - cx j = -(1 / 2)) ↔
    ∃ k : ℕ, k < 2 * 2 ∧ x = (k : ℝ) + 1 := by
  constructor
  · rintro ⟨j, h | h⟩ <;> cases j <;> simp only [cx_true, cx_false] at h
    · exact ⟨1, by norm_num, by push_cast; linarith⟩
    · exact ⟨3, by norm_num, by push_cast; linarith⟩
    · exact ⟨0, by norm_num, by push_cast; linarith⟩
    · exact ⟨2, by norm_num, by push_cast; linarith⟩
  · rintro ⟨k, hk, rfl⟩
    interval_cases k
    · exact ⟨false, Or.inr (by rw [cx_false]; norm_num)⟩
    · exact ⟨false, Or.inl (by rw [cx_false]; norm_num)⟩
    · exact ⟨true, Or.inr (by rw [cx_true]; norm_num)⟩
    · exact ⟨true, Or.inl (by rw [cx_true]; norm_num)⟩

theorem cobθ_collar {Θ : Bool → ℝ → ℝ} {θ₀ θ₁ : Bool → ℝ}
    (h₀ : ∀ j t, t ≤ 1 / 3 → Θ j t = θ₀ j) (h₁ : ∀ j t, 2 / 3 ≤ t → Θ j t = θ₁ j) :
    ∃ δ > (0 : ℝ), ∀ p : (ℝ × ℝ) × ℝ,
      (p.2 ∈ Icc 0 δ → (p ∈ cobθ Θ ↔ p.1 ∈ tangθ θ₀)) ∧
      (p.2 ∈ Icc (1 - δ) 1 → (p ∈ cobθ Θ ↔ p.1 ∈ tangθ θ₁)) ∧
      (p.1.2 ∈ Icc 0 δ → (p ∈ cobθ Θ ↔ p.2 ∈ Icc (0 : ℝ) 1 ∧
        ∃ k : ℕ, k < 2 * 2 ∧ p.1.1 = k + 1)) ∧
      (p.1.2 ∈ Icc (1 - δ) 1 → (p ∈ cobθ Θ ↔ p.2 ∈ Icc (0 : ℝ) 1 ∧
        ∃ k : ℕ, k < 2 * 2 ∧ p.1.1 = k + 1)) := by
  have hside : ∀ p : (ℝ × ℝ) × ℝ, 4 / 9 ≤ |p.1.2 - 1 / 2| → p.1.2 ∈ Icc (0 : ℝ) 1 →
      (p ∈ cobθ Θ ↔ p.2 ∈ Icc (0 : ℝ) 1 ∧ ∃ k : ℕ, k < 2 * 2 ∧ p.1.1 = k + 1) := by
    intro p hv hy
    rw [← strands_iff]
    have key : ∀ j : Bool, Gf (cx j) (Θ j) p = 0 ↔
        (p.1.1 - cx j = 1 / 2 ∨ p.1.1 - cx j = -(1 / 2)) := by
      intro j
      rw [← Γ_zero (v := p.1.2 - 1 / 2)]
      unfold Gf Γ
      rw [β_eq_zero hv]
      simp
    simp only [cobθ, mem_ofPred_eq, key]
    exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hy, h.1, h.2⟩⟩
  refine ⟨1 / 18, by norm_num, fun p => ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨ht0, ht1⟩
    have e : ∀ j, Θ j p.2 = θ₀ j := fun j => h₀ j p.2 (by linarith)
    simp only [cobθ, tangθ, mem_ofPred_eq, Gf, e]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨ht0, by linarith⟩, h.2⟩⟩
  · rintro ⟨ht0, ht1⟩
    have e : ∀ j, Θ j p.2 = θ₁ j := fun j => h₁ j p.2 (by linarith)
    simp only [cobθ, tangθ, mem_ofPred_eq, Gf, e]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨by linarith, ht1⟩, h.2⟩⟩
  · rintro ⟨hy0, hy1⟩
    refine hside p ?_ ⟨hy0, by linarith⟩
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rintro ⟨hy0, hy1⟩
    refine hside p ?_ ⟨by linarith, hy1⟩
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Off the open cylinder over a disc, the cobordism is a product. -/
theorem cobθ_off {Θ : Bool → ℝ → ℝ} {θ₀ : Bool → ℝ} (x : Bool)
    (hx : ∀ t, 0 ≤ Θ x t) (hx0 : 0 ≤ θ₀ x) (h : ∀ j, j ≠ x → ∀ t, Θ j t = θ₀ j) :
    cobθ Θ \ {p | p.1 ∈ interior (disc x)} =
      FlatTangle.Cobordism.product (tangθ θ₀) \ {p | p.1 ∈ interior (disc x)} := by
  ext p
  simp only [Set.mem_sdiff, cobθ, FlatTangle.Cobordism.product, tangθ, mem_ofPred_eq, Gf]
  have key : p.1 ∉ interior (disc x) → ∀ j : Bool,
      (Γ (p.1.1 - cx j) (p.1.2 - 1 / 2) (Θ j p.2) = 0 ↔
        Γ (p.1.1 - cx j) (p.1.2 - 1 / 2) (θ₀ j) = 0) := by
    intro hp j
    by_cases hj : j = x
    · subst hj
      rw [mem_interior_disc, not_and_or, not_lt, not_lt] at hp
      rw [Γ_off (hx p.2) hp, Γ_off hx0 hp]
    · rw [h j hj]
  constructor
  · rintro ⟨⟨hy, ht, j, hj⟩, hp⟩
    exact ⟨⟨⟨hy, j, (key hp j).1 hj⟩, ht⟩, hp⟩
  · rintro ⟨⟨⟨hy, j, hj⟩, ht⟩, hp⟩
    exact ⟨⟨hy, ht, j, (key hp j).2 hj⟩, hp⟩

/-- Inside the closed cylinder over a disc, only the site of the disc is seen. -/
theorem cobθ_inter_disc {Θ : Bool → ℝ → ℝ} (hΘ0 : ∀ j t, 0 ≤ Θ j t) (x : Bool)
    (p : (ℝ × ℝ) × ℝ) : p ∈ cobθ Θ ∩ {p | p.1 ∈ disc x} ↔
      |p.1.2 - 1 / 2| ≤ 4 / 9 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
        Γ (p.1.1 - cx x) (p.1.2 - 1 / 2) (Θ x p.2) = 0 := by
  constructor
  · rintro ⟨⟨_, ht, j', hj'⟩, hd⟩
    rw [mem_ofPred_eq, mem_disc] at hd
    have := site_unique hd.1 (Γ_bound (hΘ0 j' p.2) hj')
    subst this
    exact ⟨hd.2, ht, hj'⟩
  · rintro ⟨hv, ht, hΓ⟩
    have hu := Γ_bound (hΘ0 x p.2) hΓ
    have hv' := abs_le.1 hv
    refine ⟨⟨⟨by linarith, by linarith⟩, ht, x, hΓ⟩, ?_⟩
    rw [mem_ofPred_eq, mem_disc]
    exact ⟨by linarith, hv⟩

end TC

namespace TC

open Filter Topology Set Metric

/-- The denominator of the second coordinate of the chart. -/
noncomputable def Dn (v t : ℝ) : ℝ := (1 - t) * (4 / 9) + t * |v|

theorem Dn_pos {u v t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hΓ : Γ u v (τ t) = 0) :
    0 < Dn v t := by
  unfold Dn
  have h1 : 0 ≤ (1 - t) * (4 / 9) := mul_nonneg (by linarith) (by norm_num)
  have h2 : 0 ≤ t * |v| := mul_nonneg ht0 (abs_nonneg v)
  by_contra hneg
  have hneg := not_lt.1 hneg
  have h3 : (1 - t) * (4 / 9) = 0 := by linarith
  have h4 : t * |v| = 0 := by linarith
  have ht : t = 1 := by linarith
  rw [ht, one_mul] at h4
  have hv0 : v = 0 := abs_eq_zero.1 h4
  rw [ht, hv0, τ_of_ge (by norm_num)] at hΓ
  unfold Γ at hΓ
  rw [β_zero] at hΓ
  nlinarith [sq_nonneg u]

theorem Φ_range {u v t : ℝ} (hv : |v| ≤ 4 / 9) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hΓ : Γ u v (τ t) = 0) : |u * (2 - t)| ≤ 1 ∧ |v / Dn v t| ≤ 1 := by
  have hD := Dn_pos ht0 ht1 hΓ
  have hu := Γ_bound (τ_nonneg t) hΓ
  constructor
  · rw [abs_mul, abs_of_pos (show 0 < 2 - t by linarith)]
    nlinarith [abs_nonneg u]
  · rw [abs_div, abs_of_pos hD, div_le_one hD]
    unfold Dn
    nlinarith [abs_nonneg v]

theorem Φ_inj_aux {u v t u' v' t' : ℝ} (hv : |v| ≤ 4 / 9) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hΓ : Γ u v (τ t) = 0) (hv' : |v'| ≤ 4 / 9) (ht0' : 0 ≤ t') (ht1' : t' ≤ 1)
    (hΓ' : Γ u' v' (τ t') = 0) (h1 : u * (2 - t) = u' * (2 - t'))
    (h2 : v / Dn v t = v' / Dn v' t') (htt : t ≤ t') : u = u' ∧ v = v' ∧ t = t' := by
  have hD := Dn_pos ht0 ht1 hΓ
  have hD' := Dn_pos ht0' ht1' hΓ'
  have hcross : v * Dn v' t' = v' * Dn v t := by
    rw [div_eq_div_iff hD.ne' hD'.ne'] at h2; exact h2
  have habs : |v| * Dn v' t' = |v'| * Dn v t := by
    have := congrArg abs hcross
    rwa [abs_mul, abs_mul, abs_of_pos hD', abs_of_pos hD] at this
  have hstar : 4 / 9 * (|v'| - |v|) * (1 - t) + (t' - t) * |v| * (4 / 9 - |v'|) = 0 := by
    unfold Dn at habs; linarith
  rcases htt.eq_or_lt with heq | hlt
  · subst heq
    have hu : u = u' := mul_right_cancel₀ (show (2 - t) ≠ 0 by linarith) h1
    subst hu
    have habsv : |v| = |v'| := by
      rcases eq_or_lt_of_le ht1 with h | h
      · rw [h, τ_of_ge (by norm_num)] at hΓ hΓ'
        unfold Γ at hΓ hΓ'
        exact β_inj hv hv' (by linarith)
      · have h3 : 4 / 9 * (|v'| - |v|) * (1 - t) = 0 := by linarith
        have h4 : (0 : ℝ) < 1 - t := by linarith
        rcases mul_eq_zero.1 h3 with h5 | h5
        · linarith
        · linarith
    have hDD : Dn v' t = Dn v t := by unfold Dn; rw [habsv]
    rw [hDD] at hcross
    exact ⟨rfl, mul_right_cancel₀ hD.ne' hcross, rfl⟩
  · exfalso
    have h1t : 0 < 1 - t := by linarith
    have hvle : |v'| ≤ |v| := by
      by_contra hcon
      have hcon := not_le.1 hcon
      have e1 : 0 < 4 / 9 * (|v'| - |v|) * (1 - t) :=
        mul_pos (mul_pos (by norm_num) (sub_pos.2 hcon)) h1t
      have e2 : 0 ≤ (t' - t) * |v| * (4 / 9 - |v'|) :=
        mul_nonneg (mul_nonneg (by linarith) (abs_nonneg v)) (by linarith)
      linarith
    have hβ : β v ≤ β v' := β_anti hvle
    have hτ : τ t ≤ τ t' := τ_mono htt
    have hτ0 := τ_nonneg t
    have hβ0 := β_nonneg v
    have hβ0' := β_nonneg v'
    have hchain1 : τ t * β v ≤ τ t * β v' := mul_le_mul_of_nonneg_left hβ hτ0
    have hchain2 : τ t * β v' ≤ τ t' * β v' := mul_le_mul_of_nonneg_right hτ hβ0'
    have hB : 0 < (2 - t) ^ 2 := pow_pos (by linarith) 2
    have hA : (2 - t') ^ 2 < (2 - t) ^ 2 := by nlinarith
    have hu2 : u ^ 2 ≤ u' ^ 2 := by
      have hC : u ^ 2 * (2 - t) ^ 2 ≤ u' ^ 2 * (2 - t) ^ 2 := by
        calc u ^ 2 * (2 - t) ^ 2 = u' ^ 2 * (2 - t') ^ 2 := by rw [← mul_pow, ← mul_pow, h1]
          _ ≤ u' ^ 2 * (2 - t) ^ 2 := mul_le_mul_of_nonneg_left hA.le (sq_nonneg u')
      exact le_of_mul_le_mul_right hC hB
    unfold Γ at hΓ hΓ'
    have heq1 : τ t * β v = τ t' * β v' := by linarith
    have hu2eq : u ^ 2 = u' ^ 2 := by linarith
    have hu0 : u = 0 := by
      have e : u ^ 2 * (2 - t) ^ 2 = u ^ 2 * (2 - t') ^ 2 := by
        rw [← mul_pow, h1, mul_pow, hu2eq]
      have h3 : u ^ 2 * ((2 - t) ^ 2 - (2 - t') ^ 2) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
      · linarith
    have hprod : τ t * β v = 1 / 4 := by rw [hu0] at hΓ; linarith
    have hτpos : 0 < τ t := by
      by_contra hcon
      have := not_lt.1 hcon
      nlinarith
    have heq2 : τ t * β v = τ t * β v' := by linarith
    have hββ : β v = β v' := mul_left_cancel₀ hτpos.ne' heq2
    have habsv : |v| = |v'| := β_inj hv hv' hββ
    have hβpos' : 0 < β v' := by
      by_contra hcon
      have := not_lt.1 hcon
      nlinarith
    have heq3 : τ t * β v' = τ t' * β v' := by linarith
    have hττ : τ t = τ t' := mul_right_cancel₀ hβpos'.ne' heq3
    rw [habsv] at hstar
    have h5 : (t' - t) * (|v'| * (4 / 9 - |v'|)) = 0 := by linarith
    rcases mul_eq_zero.1 h5 with h6 | h6
    · linarith
    · rcases mul_eq_zero.1 h6 with h | h
      · have hv0' : v' = 0 := abs_eq_zero.1 h
        rw [hv0', β_zero] at heq3 hββ
        rw [hββ] at hprod
        have e1 : τ t = 1 / 2 := by linarith
        have e2 : τ t' = 1 / 2 := by linarith
        rw [τ_eq_half] at e1 e2
        linarith
      · have := β_eq_zero (v := v') (by linarith)
        linarith

theorem Φ_inj {u v t u' v' t' : ℝ} (hv : |v| ≤ 4 / 9) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hΓ : Γ u v (τ t) = 0) (hv' : |v'| ≤ 4 / 9) (ht0' : 0 ≤ t') (ht1' : t' ≤ 1)
    (hΓ' : Γ u' v' (τ t') = 0) (h1 : u * (2 - t) = u' * (2 - t'))
    (h2 : v / Dn v t = v' / Dn v' t') : u = u' ∧ v = v' ∧ t = t' := by
  rcases le_total t t' with h | h
  · exact Φ_inj_aux hv ht0 ht1 hΓ hv' ht0' ht1' hΓ' h1 h2 h
  · obtain ⟨e1, e2, e3⟩ := Φ_inj_aux hv' ht0' ht1' hΓ' hv ht0 ht1 hΓ h1.symm h2.symm h
    exact ⟨e1.symm, e2.symm, e3.symm⟩

theorem Φ_surj {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ∃ u v t : ℝ, |v| ≤ 4 / 9 ∧ 0 ≤ t ∧ t ≤ 1 ∧ Γ u v (τ t) = 0 ∧ u * (2 - t) = a ∧
      v / Dn v t = b := by
  have ha0 := abs_nonneg a
  have hb0 := abs_nonneg b
  rcases hb.eq_or_lt with hb1 | hb1
  · rcases le_or_gt (1 / 2) |a| with ha2 | ha2
    ·
      have hane : |a| ≠ 0 := by linarith
      have hbv : |b * (4 / 9)| = 4 / 9 := by
        rw [abs_mul, hb1, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 9)]; ring
      refine ⟨a / (2 * |a|), b * (4 / 9), 2 - 2 * |a|, hbv.le, by linarith, by linarith, ?_, ?_, ?_⟩
      · unfold Γ
        rw [β_eq_zero hbv.ge, div_pow, mul_pow, sq_abs]
        have : a ≠ 0 := fun h => hane (by rw [h, abs_zero])
        field_simp
        ring
      · field_simp
        ring
      · unfold Dn
        rw [hbv]
        field_simp
        ring
    ·
      have hIVT := intermediate_value_Icc' (show (0 : ℝ) ≤ 4 / 9 by norm_num)
        β_contDiff.continuous.continuousOn
      have hβ49 : β (4 / 9) = 0 :=
        β_eq_zero (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 4 / 9)])
      have ha3 : a ^ 2 < 1 / 4 := by
        have := sq_lt_sq' (by linarith) ha2
        rw [sq_abs] at this
        linarith [this]
      obtain ⟨w, ⟨hw0, hw1⟩, hw⟩ := hIVT (show 1 / 4 - a ^ 2 ∈ Icc (β (4 / 9)) (β 0) by
        rw [hβ49, β_zero]
        constructor
        · linarith
        · nlinarith [sq_nonneg a])
      have hwpos : 0 < w := by
        rcases hw0.eq_or_lt with h | h
        · rw [← h, β_zero] at hw
          nlinarith [sq_nonneg a]
        · exact h
      have hbw : |b * w| = w := by rw [abs_mul, hb1, abs_of_pos hwpos, one_mul]
      have hβbw : β (b * w) = β w := by rw [← β_abs, hbw]
      refine ⟨a, b * w, 1, by rw [hbw]; exact hw1, zero_le_one, le_rfl, ?_, by ring, ?_⟩
      · unfold Γ
        rw [τ_of_ge (by norm_num), hβbw, hw]
        ring
      · unfold Dn
        rw [hbw]
        field_simp
        ring
  ·
    have hq : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - |b| * t := by
      rintro t ⟨h0, h1⟩
      nlinarith
    have hcont : ContinuousOn (fun t : ℝ => (a / (2 - t)) ^ 2 - 1 / 4 +
        τ t * β (b * (1 - t) * (4 / 9) / (1 - |b| * t))) (Icc 0 1) := by
      have hc1 : ContinuousOn (fun t : ℝ => a / (2 - t)) (Icc 0 1) :=
        continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          (fun t ht => by have := ht.2; intro h; linarith)
      have hc2 : ContinuousOn (fun t : ℝ => b * (1 - t) * (4 / 9) / (1 - |b| * t)) (Icc 0 1) :=
        ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht => (hq t ht).ne')
      exact ((hc1.pow 2).sub continuousOn_const).add
        (τ_contDiff.continuous.continuousOn.mul (β_contDiff.continuous.comp_continuousOn hc2))
    have hG0 : (a / (2 - 0)) ^ 2 - 1 / 4 + τ 0 * β (b * (1 - 0) * (4 / 9) / (1 - |b| * 0)) ≤ 0 := by
      rw [τ_of_le (by norm_num)]
      have := sq_le_sq' (by linarith) ha
      rw [sq_abs] at this
      have e : (a / (2 - 0)) ^ 2 = a ^ 2 / 4 := by ring
      rw [e]
      linarith
    have hG1 : 0 < (a / (2 - 1)) ^ 2 - 1 / 4 + τ 1 * β (b * (1 - 1) * (4 / 9) / (1 - |b| * 1)) := by
      rw [τ_of_ge (by norm_num)]
      have e : b * (1 - 1) * (4 / 9) / (1 - |b| * 1) = 0 := by simp
      rw [e, β_zero]
      have e2 : (a / (2 - 1)) ^ 2 = a ^ 2 := by norm_num
      rw [e2]
      nlinarith [sq_nonneg a]
    obtain ⟨t, ⟨ht0, ht1⟩, hG⟩ := intermediate_value_Icc zero_le_one hcont ⟨hG0, hG1.le⟩
    simp only at hG
    have ht1' : t < 1 := by
      rcases ht1.eq_or_lt with h | h
      · rw [h] at hG; linarith
      · exact h
    have hqt := hq t ⟨ht0, ht1⟩
    have h1t : 0 < 1 - t := by linarith
    have hqne : 1 - |b| * t ≠ 0 := hqt.ne'
    have h1tne : 1 - t ≠ 0 := h1t.ne'
    have habsw : |b * (1 - t) * (4 / 9) / (1 - |b| * t)| = |b| * (1 - t) * (4 / 9) / (1 - |b| * t) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos h1t, abs_of_pos hqt,
        abs_of_pos (by norm_num : (0 : ℝ) < 4 / 9)]
    have hDn : Dn (b * (1 - t) * (4 / 9) / (1 - |b| * t)) t = (1 - t) * (4 / 9) / (1 - |b| * t) := by
      unfold Dn
      rw [habsw, eq_div_iff hqne, add_mul, mul_assoc t, div_mul_cancel₀ _ hqne]
      ring
    refine ⟨a / (2 - t), b * (1 - t) * (4 / 9) / (1 - |b| * t), t, ?_, ht0, ht1, hG, ?_, ?_⟩
    · rw [habsw, div_le_iff₀ hqt]
      nlinarith
    · exact div_mul_cancel₀ a (show (2 - t) ≠ 0 by linarith)
    · rw [hDn, div_div_div_cancel_right₀ hqne, mul_assoc, mul_div_assoc,
        div_self (mul_pos h1t (by norm_num : (0 : ℝ) < 4 / 9)).ne', mul_one]

end TC

namespace TC

open Filter Topology Set Metric

theorem nonempty_homeo_of_bijOn {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space β] {s : Set α} {t : Set β} (hs : IsCompact s) (f : α → β) (hf : ContinuousOn f s)
    (hbij : BijOn f s t) : Nonempty (s ≃ₜ t) := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv f) ?_⟩
  rw [continuous_induced_rng]
  exact continuousOn_iff_continuous_domRestrict.1 hf

/-- The chart of the saddle at the site `x`. -/
noncomputable def chart (x : Bool) (p : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  ((p.1.1 - cx x) * (2 - p.2), (p.1.2 - 1 / 2) / Dn (p.1.2 - 1 / 2) p.2)

theorem saddle_homeo {Θ : Bool → ℝ → ℝ} (hΘ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Θ j))
    (hΘ0 : ∀ j t, 0 ≤ Θ j t) (x : Bool) (hx : Θ x = τ) :
    Nonempty ((cobθ Θ ∩ {p | p.1 ∈ disc x} : Set ((ℝ × ℝ) × ℝ)) ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hmem : ∀ p : (ℝ × ℝ) × ℝ, p ∈ cobθ Θ ∩ {p | p.1 ∈ disc x} ↔
      |p.1.2 - 1 / 2| ≤ 4 / 9 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
        Γ (p.1.1 - cx x) (p.1.2 - 1 / 2) (τ p.2) = 0 := by
    intro p
    rw [cobθ_inter_disc hΘ0 x p, hx]
  have hcompact : IsCompact (cobθ Θ ∩ {p | p.1 ∈ disc x}) :=
    (cobθ_isCompact hΘ hΘ0).inter_right
      ((isClosed_Icc.prod isClosed_Icc).preimage continuous_fst)
  have hcont : ContinuousOn (chart x) (cobθ Θ ∩ {p | p.1 ∈ disc x}) := by
    unfold chart
    refine ContinuousOn.prodMk (Continuous.continuousOn (by fun_prop)) ?_
    refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by unfold Dn; fun_prop)) ?_
    intro p hp
    obtain ⟨_, ht, hΓ⟩ := (hmem p).1 hp
    exact (Dn_pos ht.1 ht.2 hΓ).ne'
  have hbij : BijOn (chart x) (cobθ Θ ∩ {p | p.1 ∈ disc x})
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨hv, ht, hΓ⟩ := (hmem p).1 hp
      obtain ⟨h1, h2⟩ := Φ_range hv ht.1 ht.2 hΓ
      exact ⟨abs_le.1 h1, abs_le.1 h2⟩
    · intro p hp p' hp' h
      obtain ⟨hv, ht, hΓ⟩ := (hmem p).1 hp
      obtain ⟨hv', ht', hΓ'⟩ := (hmem p').1 hp'
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [chart] at h1 h2
      obtain ⟨e1, e2, e3⟩ := Φ_inj hv ht.1 ht.2 hΓ hv' ht'.1 ht'.2 hΓ' h1 h2
      exact Prod.ext (Prod.ext (by linarith) (by linarith)) e3
    · rintro ⟨a, b⟩ ⟨ha, hb⟩
      obtain ⟨u, v, t, hv, ht0, ht1, hΓ, h1, h2⟩ := Φ_surj (abs_le.2 ha) (abs_le.2 hb)
      refine ⟨((cx x + u, 1 / 2 + v), t), (hmem _).2 ⟨?_, ⟨ht0, ht1⟩, ?_⟩, ?_⟩
      · simp only [add_sub_cancel_left]; exact hv
      · simp only [add_sub_cancel_left]; exact hΓ
      · simp only [chart, add_sub_cancel_left, h1, h2]
  let κ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.piFinTwo ℝ (fun _ => ℝ))
  obtain ⟨hc, hn, hk⟩ := ball_image_props κ
  have hs : Convex ℝ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := (convex_Icc _ _).prod (convex_Icc _ _)
  have hs₀ : (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∈ 𝓝 (0 : ℝ × ℝ) := by
    rw [show (0 : ℝ × ℝ) = (0, 0) from rfl]
    exact prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have hsc : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨g, hg⟩ := exists_homeo_image_eq hs hs₀ hsc hc hn hk
  have himg : (g.trans κ.symm.toHomeomorph) '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    have : (g.trans κ.symm.toHomeomorph : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) = κ.symm ∘ g := rfl
    rw [this, image_comp, hg, ← image_comp]
    have : (κ.symm ∘ κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = id := by
      funext z; simp
    rw [this, image_id]
  have hbij2 : BijOn (g.trans κ.symm.toHomeomorph) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [← himg]
    exact (g.trans κ.symm.toHomeomorph).injective.injOn.bijOn_image
  exact nonempty_homeo_of_bijOn hcompact ((g.trans κ.symm.toHomeomorph) ∘ chart x)
    ((g.trans κ.symm.toHomeomorph).continuous.comp_continuousOn hcont) (hbij2.comp hbij)

end TC

namespace TC

open Filter Topology Set Metric

theorem σL_nonneg (L : Finset Bool) (j : Bool) : 0 ≤ σL L j := by
  unfold σL; split_ifs <;> norm_num

theorem σL_le_one (L : Finset Bool) (j : Bool) : σL L j ≤ 1 := by
  unfold σL; split_ifs <;> norm_num

theorem σL_cases (L : Finset Bool) (j : Bool) : σL L j = 0 ∨ σL L j = 1 := by
  unfold σL; split_ifs
  · right; rfl
  · left; rfl

theorem σL_of_mem {L : Finset Bool} {j : Bool} (h : j ∈ L) : σL L j = 1 := by
  simp [σL, h]

theorem σL_of_notMem {L : Finset Bool} {j : Bool} (h : j ∉ L) : σL L j = 0 := by
  simp [σL, h]

theorem σL_insert_of_ne (L : Finset Bool) {x j : Bool} (h : j ≠ x) :
    σL (insert x L) j = σL L j := by
  simp [σL, Finset.mem_insert, h]

/-- The time-dependent site states along the edge `(L, x)`. -/
noncomputable def ΘL (L : Finset Bool) (x j : Bool) (t : ℝ) : ℝ := if j = x then τ t else σL L j

theorem ΘL_self (L : Finset Bool) (x : Bool) : ΘL L x x = τ := by
  funext t; simp [ΘL]

theorem ΘL_of_ne (L : Finset Bool) {x j : Bool} (h : j ≠ x) (t : ℝ) : ΘL L x j t = σL L j := by
  simp [ΘL, h]

theorem ΘL_contDiff (L : Finset Bool) (x j : Bool) : ContDiff ℝ (⊤ : ℕ∞) (ΘL L x j) := by
  by_cases h : j = x
  · subst h; rw [ΘL_self]; exact τ_contDiff
  · have : ΘL L x j = fun _ => σL L j := by funext t; exact ΘL_of_ne L h t
    rw [this]; exact contDiff_const

theorem ΘL_nonneg (L : Finset Bool) (x j : Bool) (t : ℝ) : 0 ≤ ΘL L x j t := by
  unfold ΘL; split_ifs
  · exact τ_nonneg t
  · exact σL_nonneg L j

theorem ΘL_le_one (L : Finset Bool) (x j : Bool) (t : ℝ) : ΘL L x j t ≤ 1 := by
  unfold ΘL; split_ifs
  · exact τ_le_one t
  · exact σL_le_one L j

theorem ΘL_crit (L : Finset Bool) (x j : Bool) (t : ℝ) (h : ΘL L x j t = 1 / 2) :
    ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (ΘL L x j) d t := by
  by_cases hj : j = x
  · subst hj
    rw [ΘL_self] at h ⊢
    rw [τ_eq_half] at h
    rw [h]
    exact ⟨6, by norm_num, τ_hasDerivAt_half⟩
  · rw [ΘL_of_ne L hj] at h
    rcases σL_cases L j with h0 | h0 <;> rw [h0] at h <;> norm_num at h

theorem ΘL_start (L : Finset Bool) {x : Bool} (hx : x ∉ L) (j : Bool) (t : ℝ) (ht : t ≤ 1 / 3) :
    ΘL L x j t = σL L j := by
  by_cases hj : j = x
  · subst hj
    rw [ΘL_self, τ_of_le ht, σL_of_notMem hx]
  · exact ΘL_of_ne L hj t

theorem ΘL_end (L : Finset Bool) (x j : Bool) (t : ℝ) (ht : 2 / 3 ≤ t) :
    ΘL L x j t = σL (insert x L) j := by
  by_cases hj : j = x
  · subst hj
    rw [ΘL_self, τ_of_ge ht, σL_of_mem (Finset.mem_insert_self _ _)]
  · rw [ΘL_of_ne L hj, σL_insert_of_ne L hj]

/-- The smoothing at the vertex `L`. -/
noncomputable def resT (L : Finset Bool) : FlatTangle 2 2 := ⟨tangθ (σL L), isFlatTangle_tang L⟩

theorem resT_carrier (L : Finset Bool) : (resT L).carrier = tangθ (σL L) := rfl

/-- The saddle cobordism along the edge `(L, x)`. -/
noncomputable def edgeC (L : Finset Bool) (x : Bool) (h : x ∉ L) :
    FlatTangle.Cobordism (resT L) (resT (insert x L)) where
  carrier := cobθ (ΘL L x)
  isCompact := cobθ_isCompact (ΘL_contDiff L x) (ΘL_nonneg L x)
  subset := cobθ_subset _
  smooth := cobθ_smooth (ΘL_contDiff L x) (ΘL_nonneg L x) (ΘL_le_one L x) (ΘL_crit L x)
  collar := cobθ_collar (ΘL_start L h) (ΘL_end L x)

theorem edgeC_carrier (L : Finset Bool) (x : Bool) (h : x ∉ L) :
    (edgeC L x h).carrier = cobθ (ΘL L x) := rfl

theorem res_off (L : Finset Bool) (x : Bool) (_ : x ∉ L) :
    (resT (insert x L)).carrier \ interior (disc x) = (resT L).carrier \ interior (disc x) :=
  tang_off x (σL_nonneg _ x) (σL_nonneg _ x) (fun _ hj => σL_insert_of_ne L hj)

theorem two_arcs (L : Finset Bool) (x : Bool) :
    ((resT L).carrier ∩ frontier (disc x)).ncard = 4 ∧
      CurveDiagram.ncomp ((resT L).carrier ∩ disc x) = 2 :=
  ⟨tang_frontier_ncard (σL_nonneg L) x, tang_ncomp (σL_nonneg L) x (σL_cases L x)⟩

theorem changes_pairing (L : Finset Bool) (x : Bool) (h : x ∉ L) :
    ∃ p ∈ frontier (disc x), ∃ q ∈ frontier (disc x),
      q ∈ connectedComponentIn ((resT L).carrier ∩ disc x) p ∧
        q ∉ connectedComponentIn ((resT (insert x L)).carrier ∩ disc x) p :=
  tang_pairing (σL_nonneg L) (σL_nonneg _) x (σL_of_notMem h)
    (σL_of_mem (Finset.mem_insert_self _ _))

end TC

end Given_45882cbb

noncomputable section

open CategoryTheory Limits Set ZeroObject

universe u

namespace HomologicalComplex

/-- The identity of a complex is a strong deformation retract (inclusion `𝟙`, `h = 0`).
Catalogue: qt-def-strong-deformation-retract. -/
theorem strongDeformationRetract_id {ι : Type*} {V : Type u} [Category V] [Preadditive V]
    {c : ComplexShape ι} (A : HomologicalComplex V c) :
    Nonempty (StrongDeformationRetract (𝟙 A)) :=
  ⟨{ inclusion := 𝟙 A
     homotopy := Homotopy.ofEq (by simp only [Category.comp_id])
     inclusion_comp := by simp only [Category.comp_id]
     inclusion_comp_homotopy := fun i j => by
       simp only [id_f, Homotopy.ofEq, Pi.zero_apply, comp_zero] }⟩

/-- The zero map from the (contractible) cone of `𝟙 K` to the zero complex is a strong deformation
retract, with inclusion `0`: `GF = I` holds on the target, not on the source.
Catalogue: qt-def-strong-deformation-retract. -/
theorem strongDeformationRetract_mappingCone_id {V : Type u} [Category V] [Preadditive V]
    [HasZeroObject V] [HasBinaryBiproducts V] (K : CochainComplex V ℤ) :
    Nonempty (StrongDeformationRetract (0 : CochainComplex.mappingCone (𝟙 K) ⟶ 0)) :=
  ⟨{ inclusion := 0
     homotopy := (CochainComplex.mappingCone.homotopyToZeroOfId K).trans
       (Homotopy.ofEq (by simp only [comp_zero]))
     inclusion_comp := (Limits.isZero_zero _).eq_of_src _ _
     inclusion_comp_homotopy := fun i j => by
       simp only [zero_f, Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply, add_zero,
         zero_comp] }⟩

/-- Splitting off a contractible summand, `biprod.fst : K ⊞ cone(𝟙 L) → K` is a strong
deformation retract (inclusion `biprod.inl`, `h` the contraction of the cone on the second summand).
Catalogue: qt-def-strong-deformation-retract. -/
def biprodFstRetract {V : Type u} [Category V] [Preadditive V] [HasZeroObject V]
    [HasBinaryBiproducts V] (K L : CochainComplex V ℤ) :
    StrongDeformationRetract (biprod.fst : K ⊞ CochainComplex.mappingCone (𝟙 L) ⟶ K) where
  inclusion := biprod.inl
  homotopy :=
    (Homotopy.ofEq (by rw [Category.comp_id, biprod.total]) :
      Homotopy (𝟙 _) (biprod.fst ≫ biprod.inl + (biprod.snd ≫ 𝟙 _) ≫ biprod.inr)).trans
    (((Homotopy.refl _).add
      (((CochainComplex.mappingCone.homotopyToZeroOfId L).compLeft biprod.snd).compRight
        biprod.inr)).trans (Homotopy.ofEq (by simp only [comp_zero, zero_comp, add_zero])))
  inclusion_comp := biprod.inl_fst
  inclusion_comp_homotopy := fun i j => by
    simp only [Homotopy.ofEq, Homotopy.trans_hom, Pi.zero_apply, Homotopy.add_hom,
      Homotopy.refl_hom, Homotopy.compRight_hom, Homotopy.compLeft_hom, Category.assoc, zero_add,
      add_zero, ← comp_f_assoc, BinaryBicone.inl_snd, zero_f, zero_comp]

/-- The complex `ℤ` in height `0` over `ℤ`-modules.
Catalogue: qt-def-strong-deformation-retract. -/
abbrev singleInt : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ)

/-- The projection `ℤ ⊕ cone(𝟙 ℤ) → ℤ` (heights `-1, 0`: `ℤ → ℤ ⊕ ℤ`, `a ↦ (0, a)`) is a strong
deformation retract: Bar-Natan's R2 morphism `G` (Remark 4.2, pdf p. 17) has this shape, `Ωa`
being `Ωb` plus a contractible summand.
Catalogue: qt-def-strong-deformation-retract. -/
def splitConeRetract :
    StrongDeformationRetract
      (biprod.fst : singleInt ⊞ CochainComplex.mappingCone (𝟙 singleInt) ⟶ singleInt) :=
  biprodFstRetract _ _

end HomologicalComplex

namespace FlatTangle

variable {m n : ℕ}

namespace TangleCube

/-- The empty parametrised flat `(0, 0)`-tangle.
Catalogue: qt-con-cube-of-resolutions-for-a-tangle. -/
def emptyEmbedding : FlatTangleEmbedding 0 0 where
  nA := 0
  nL := 0
  arc := fun i => i.elim0
  loop := fun i => i.elim0
  smooth_arc := fun i => i.elim0
  smooth_loop := fun i => i.elim0
  periodic := fun i => i.elim0
  immersion_arc := fun i => i.elim0
  immersion_loop := fun i => i.elim0
  arc_inj := fun i => i.elim0
  loop_inj := fun i => i.elim0
  arc_ne_loop := fun i => i.elim0
  arc_mem := fun i => i.elim0
  loop_mem := fun i => i.elim0
  ends := fun x => by simp only [markedPoints, mul_zero, not_lt_zero, false_and, or_self,
    exists_const, ofPred_false, mem_empty_iff_false, IsEmpty.exists_iff]
  vertical := fun i => i.elim0

/-- The empty flat `(0, 0)`-tangle.
Catalogue: qt-con-cube-of-resolutions-for-a-tangle. -/
def emptyTangle : FlatTangle 0 0 :=
  ⟨∅, emptyEmbedding,
    by simp only [FlatTangleEmbedding.image, emptyEmbedding, iUnion_of_empty, union_self]⟩

end TangleCube

end FlatTangle
