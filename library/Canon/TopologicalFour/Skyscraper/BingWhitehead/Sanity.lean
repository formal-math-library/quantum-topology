/-
Tests for Bing and Whitehead doubles and mixed Bing–Whitehead sequences.
-/
import Canon.TopologicalFour.Skyscraper.BingWhitehead
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Tests for Bing and Whitehead doubles

The standard doubles are embedded tubes in the inside of the solid torus, disjoint in the Bing
double, of winding number zero, and the core of one piece passes exactly twice through the flat
disc of the other (of itself, for the Whitehead double).  A Bing double is never connected, one
copy gives the plain doubles back, and every word has a mixed sequence in the solid torus.
-/

namespace TopologicalFour.BingWhiteheadTest

open Set Metric Topology

/-- The middle point of the cross section. -/
noncomputable def centre : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩

theorem abs_re_im_le_one (q : SolidTorus) :
    |(q.1 : ℂ).re| ≤ 1 ∧ |(q.1 : ℂ).im| ≤ 1 ∧ |(q.2 : ℂ).re| ≤ 1 ∧ |(q.2 : ℂ).im| ≤ 1 :=
  have hu := q.1.norm_coe
  have hw : ‖(q.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.2.2
  ⟨(Complex.abs_re_le_norm _).trans hu.le, (Complex.abs_im_le_norm _).trans hu.le,
    (Complex.abs_re_le_norm _).trans hw, (Complex.abs_im_le_norm _).trans hw⟩

/-- Concentric ellipses with different half axes do not meet. -/
theorem ellipse_disjoint {A A' R R' x x' y y' : ℝ} (hA : 0 < A) (hAA : A < A') (hR : 0 < R)
    (hRR : R < R') (h1 : A * x = A' * x') (h2 : R * y = R' * y') (hu : x * x + y * y = 1)
    (hu' : x' * x' + y' * y' = 1) : False := by
  have sA : A * A < A' * A' := by nlinarith
  have sR : R * R < R' * R' := by nlinarith
  have ex : A * A * (x * x - x' * x') = (A' * A' - A * A) * (x' * x') := by
    linear_combination (A * x + A' * x') * h1
  have ey : R * R * (y * y - y' * y') = (R' * R' - R * R) * (y' * y') := by
    linear_combination (R * y + R' * y') * h2
  have px : 0 ≤ x * x - x' * x' := (mul_nonneg_iff_of_pos_left (mul_pos hA hA)).1
    (ex ▸ mul_nonneg (sub_nonneg.2 sA.le) (mul_self_nonneg _))
  have py : 0 ≤ y * y - y' * y' := (mul_nonneg_iff_of_pos_left (mul_pos hR hR)).1
    (ey ▸ mul_nonneg (sub_nonneg.2 sR.le) (mul_self_nonneg _))
  rw [show x * x - x' * x' = 0 by linarith, mul_zero, eq_comm, mul_eq_zero] at ex
  rw [show y * y - y' * y' = 0 by linarith, mul_zero, eq_comm, mul_eq_zero] at ey
  rcases ex with h | h
  · linarith
  rcases ey with h' | h'
  · linarith
  linarith

/-- A tube determines its angle coordinates from the offset and the swept angle. -/
theorem eq_of_tubeAngle_eq {a : ℝ} (ha : 1 ≤ a) {q q' : SolidTorus}
    (h1 : tubeAngle a q = tubeAngle a q') (h2 : tubeOffset q = tubeOffset q') : q = q' := by
  have hi := congrArg Complex.im h2
  have hr := congrArg Complex.re h2
  simp [tubeOffset] at hi hr
  have hre := abs_le.1 (abs_re_im_le_one q).2.2.1
  have hre' := abs_le.1 (abs_re_im_le_one q').2.2.1
  have hu := Complex.sq_norm (q.1 : ℂ)
  have hu' := Complex.sq_norm (q'.1 : ℂ)
  rw [q.1.norm_coe, one_pow, Complex.normSq_apply] at hu
  rw [q'.1.norm_coe, one_pow, Complex.normSq_apply] at hu'
  simp only [tubeAngle] at h1
  have heq : (q.2 : ℂ).re = (q'.2 : ℂ).re := by
    rcases lt_trichotomy (q.2 : ℂ).re (q'.2 : ℂ).re with hlt | he | hlt
    · exact (ellipse_disjoint (by linarith) (by linarith) (by linarith) (by linarith) h1 hr
        hu.symm hu'.symm).elim
    · exact he
    · exact (ellipse_disjoint (by linarith) (by linarith) (by linarith) (by linarith) h1.symm
        hr.symm hu'.symm hu.symm).elim
  rw [heq] at h1 hr
  refine Prod.ext (Circle.ext (Complex.ext ?_ ?_)) (Subtype.ext (Complex.ext heq hi))
  · exact mul_left_cancel₀ (by linarith) h1
  · exact mul_left_cancel₀ (by linarith) hr

/-- The offset of a tube is small across its plane, and near the ends of the ellipse if it is
small in its plane as well. -/
theorem offset_bounds (q : SolidTorus) :
    |(tubeOffset q).im| ≤ 1 / 16 ∧
      (|(tubeOffset q).re| ≤ 1 / 16 → 48 / 49 ≤ (q.1 : ℂ).re ^ 2) := by
  obtain ⟨-, -, hre, him⟩ := abs_re_im_le_one q
  have hu := Complex.sq_norm (q.1 : ℂ)
  rw [q.1.norm_coe, one_pow, Complex.normSq_apply] at hu
  refine ⟨?_, fun h => ?_⟩
  · simp only [tubeOffset, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re]
    rw [abs_le] at him ⊢
    constructor <;> linarith
  · simp [tubeOffset] at h
    rw [abs_of_pos (show (0 : ℝ) < 2⁻¹ + (q.2 : ℂ).re / 16 by
      linarith [(abs_le.1 hre).1])] at h
    have h7 : |(q.1 : ℂ).im| ≤ 1 / 7 := by
      nlinarith [(abs_le.1 hre).1, abs_nonneg (q.1 : ℂ).im]
    nlinarith [abs_le.1 h7, sq_abs (q.1 : ℂ).im, abs_nonneg (q.1 : ℂ).im]

/-- The swept angle is at most the long half axis and the radius of the tube, and near it when
the point lies near an end of the ellipse. -/
theorem tubeAngle_bounds {a : ℝ} (ha : 1 ≤ a) (q : SolidTorus) :
    |tubeAngle a q| ≤ a + 1 / 16 ∧
      (48 / 49 ≤ (q.1 : ℂ).re ^ 2 → (a - 1 / 16) * (48 / 49) ≤ |tubeAngle a q|) := by
  obtain ⟨hx, -, hre, -⟩ := abs_re_im_le_one q
  have hp : |a + (q.2 : ℂ).re / 16| = a + (q.2 : ℂ).re / 16 :=
    abs_of_pos (by linarith [(abs_le.1 hre).1])
  rw [tubeAngle, abs_mul, hp]
  refine ⟨?_, fun h => ?_⟩
  · nlinarith [(abs_le.1 hre).1, (abs_le.1 hre).2, abs_nonneg (q.1 : ℂ).re]
  · have hx' : 48 / 49 ≤ |(q.1 : ℂ).re| := by
      nlinarith [sq_abs (q.1 : ℂ).re, abs_nonneg (q.1 : ℂ).re]
    exact mul_le_mul (by linarith [(abs_le.1 hre).1]) hx' (by norm_num)
      (by linarith [(abs_le.1 hre).1])

theorem bingTube_apply (q : SolidTorus) :
    ((bingTube 0 q).1 = Circle.exp (tubeAngle 2 q) ∧ ((bingTube 0 q).2 : ℂ) = tubeOffset q) ∧
      ((bingTube 1 q).1 = Circle.exp (Real.pi + tubeAngle 2 q) ∧
        ((bingTube 1 q).2 : ℂ) = Complex.I * tubeOffset q) := by
  simp [bingTube, turnedOffset]

theorem whiteheadTube_apply (q : SolidTorus) :
    (whiteheadTube q).1 = Circle.exp (tubeAngle 4 q) ∧
      ((whiteheadTube q).2 : ℂ) = Circle.exp (tubeAngle 4 q / 4) * tubeOffset q :=
  ⟨rfl, rfl⟩

/-- Each piece of the standard Bing double is an embedded solid torus. -/
theorem isEmbedding_bingTube (b : Fin 2) : IsEmbedding (bingTube b) := by
  refine ((bingTube b).continuous.isClosedEmbedding fun q q' h => ?_).isEmbedding
  have hang : ∀ c : ℝ, Circle.exp (c + tubeAngle 2 q) = Circle.exp (c + tubeAngle 2 q') →
      tubeAngle 2 q = tubeAngle 2 q' := fun c he => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    have b1 := abs_le.1 (tubeAngle_bounds (one_le_two (α := ℝ)) q).1
    have b2 := abs_le.1 (tubeAngle_bounds (one_le_two (α := ℝ)) q').1
    obtain rfl : m = 0 := by
      have hlo : (-1 : ℝ) < m := by nlinarith [Real.pi_gt_three]
      have hhi : (m : ℝ) < 1 := by nlinarith [Real.pi_gt_three]
      norm_cast at hlo hhi; omega
    simpa using hm
  fin_cases b
  · obtain ⟨⟨h1, h2⟩, -⟩ := bingTube_apply q
    obtain ⟨⟨h1', h2'⟩, -⟩ := bingTube_apply q'
    refine eq_of_tubeAngle_eq one_le_two (hang 0 ?_) (h2 ▸ h2' ▸ ?_)
    · simp only [zero_add, ← h1, ← h1']; exact congrArg Prod.fst h
    · exact congrArg (fun x : SolidTorus => (x.2 : ℂ)) h
  · obtain ⟨-, h1, h2⟩ := bingTube_apply q
    obtain ⟨-, h1', h2'⟩ := bingTube_apply q'
    refine eq_of_tubeAngle_eq one_le_two (hang Real.pi ?_)
      (mul_left_cancel₀ Complex.I_ne_zero (h2 ▸ h2' ▸ ?_))
    · simp only [← h1, ← h1']; exact congrArg Prod.fst h
    · exact congrArg (fun x : SolidTorus => (x.2 : ℂ)) h

/-- The two pieces of the standard Bing double are disjoint. -/
theorem disjoint_bingTube : Disjoint (range (bingTube 0)) (range (bingTube 1)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨q, rfl⟩ ⟨q', h⟩
  obtain ⟨-, h1', h2'⟩ := bingTube_apply q'
  obtain ⟨⟨h1, h2⟩, -⟩ := bingTube_apply q
  have ho : tubeOffset q = Complex.I * tubeOffset q' := by
    rw [← h2, ← h2', congrArg (fun x : SolidTorus => (x.2 : ℂ)) h]
  obtain ⟨hq, hq₂⟩ := offset_bounds q
  obtain ⟨hq', hq'₂⟩ := offset_bounds q'
  have hre : (tubeOffset q).re = -(tubeOffset q').im := by rw [ho]; simp
  have him : (tubeOffset q).im = (tubeOffset q').re := by rw [ho]; simp
  have n1 := (tubeAngle_bounds one_le_two q).2 (hq₂ (by rw [hre, abs_neg]; exact hq'))
  have n2 := (tubeAngle_bounds one_le_two q').2 (hq'₂ (by rw [← him]; exact hq))
  have c1 := (tubeAngle_bounds (one_le_two (α := ℝ)) q).1
  have c2 := (tubeAngle_bounds (one_le_two (α := ℝ)) q').1
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (show Circle.exp (tubeAngle 2 q) = Circle.exp (Real.pi + tubeAngle 2 q') by
      rw [← h1, ← h1', congrArg Prod.fst h])
  have hm' : tubeAngle 2 q - tubeAngle 2 q' = (2 * m + 1 : ℤ) * Real.pi := by
    push_cast; linarith
  rw [abs_le] at c1 c2
  have hb : -2 < (m : ℝ) ∧ (m : ℝ) < 1 := by
    push_cast at hm'; constructor <;> nlinarith [Real.pi_gt_three]
  obtain rfl | rfl : m = -1 ∨ m = 0 := by
    obtain ⟨hlo, hhi⟩ := hb; norm_cast at hlo hhi; omega
  all_goals
    push_cast at hm'
    rcases le_abs.1 n1 with d1 | d1 <;> rcases le_abs.1 n2 with d2 | d2 <;>
      linarith [Real.pi_lt_d2, Real.pi_gt_d2]

/-- The standard Whitehead double is an embedded solid torus. -/
theorem isEmbedding_whiteheadTube : IsEmbedding whiteheadTube := by
  refine (whiteheadTube.continuous.isClosedEmbedding fun q q' h => ?_).isEmbedding
  obtain ⟨h1, h2⟩ := whiteheadTube_apply q
  obtain ⟨h1', h2'⟩ := whiteheadTube_apply q'
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (show Circle.exp (tubeAngle 4 q) = Circle.exp (tubeAngle 4 q') by
      rw [← h1, ← h1', congrArg Prod.fst h])
  have ho : (Circle.exp (tubeAngle 4 q' / 4 + m * (Real.pi / 2)) : ℂ) * tubeOffset q =
      Circle.exp (tubeAngle 4 q' / 4) * tubeOffset q' := by
    rw [show tubeAngle 4 q' / 4 + m * (Real.pi / 2) = tubeAngle 4 q / 4 by rw [hm]; ring,
      ← h2, ← h2', congrArg (fun x : SolidTorus => (x.2 : ℂ)) h]
  have h4 : (1 : ℝ) ≤ 4 := by norm_num
  have b1 := abs_le.1 (tubeAngle_bounds h4 q).1
  have b2 := abs_le.1 (tubeAngle_bounds h4 q').1
  rcases eq_or_ne m 0 with rfl | hne
  · simp only [Int.cast_zero, zero_mul, add_zero] at ho hm
    exact eq_of_tubeAngle_eq h4 hm (mul_left_cancel₀ (Circle.coe_ne_zero _) ho)
  exfalso
  have hm1 : m = 1 ∨ m = -1 := by
    have hlo : (-2 : ℝ) < m := by nlinarith [Real.pi_gt_three]
    have hhi : (m : ℝ) < 2 := by nlinarith [Real.pi_gt_three]
    norm_cast at hlo hhi; omega
  have hswap : |(tubeOffset q).re| = |(tubeOffset q').im| ∧
      |(tubeOffset q).im| = |(tubeOffset q').re| := by
    rw [Circle.exp_add, Circle.coe_mul, mul_assoc] at ho
    have := mul_left_cancel₀ (Circle.coe_ne_zero _) ho
    rw [← this, Circle.coe_exp]
    rcases hm1 with rfl | rfl <;>
      simp [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  obtain ⟨hq, hq₂⟩ := offset_bounds q
  obtain ⟨hq', hq'₂⟩ := offset_bounds q'
  have n1 := (tubeAngle_bounds h4 q).2 (hq₂ (hswap.1 ▸ hq'))
  have n2 := (tubeAngle_bounds h4 q').2 (hq'₂ (hswap.2 ▸ hq))
  rcases hm1 with rfl | rfl <;> push_cast at hm <;>
    rcases le_abs.1 n1 with d1 | d1 <;> rcases le_abs.1 n2 with d2 | d2 <;>
      linarith [Real.pi_lt_d2, Real.pi_gt_d2]

/-- Every piece has winding number zero: its angle has a real lift. -/
theorem winding_zero :
    (∀ b, ∃ L : C(SolidTorus, ℝ), ∀ q, (bingTube b q).1 = Circle.exp (L q)) ∧
      ∃ L : C(SolidTorus, ℝ), ∀ q, (whiteheadTube q).1 = Circle.exp (L q) := by
  refine ⟨fun b => ?_, ⟨⟨_, continuous_tubeAngle 4⟩, fun q => (whiteheadTube_apply q).1⟩⟩
  fin_cases b
  · exact ⟨⟨_, continuous_tubeAngle 2⟩, fun q => (bingTube_apply q).1.1⟩
  · exact ⟨⟨_, (continuous_tubeAngle 2).const_add Real.pi⟩, fun q => (bingTube_apply q).2.1⟩

/-- The tubes lie in the inside of the solid torus. -/
theorem tubes_interior (q : SolidTorus) :
    (∀ b, ‖((bingTube b q).2 : ℂ)‖ < 1) ∧ ‖((whiteheadTube q).2 : ℂ)‖ < 1 := by
  have := norm_tubeOffset_le q
  refine ⟨fun b => ?_, by rw [(whiteheadTube_apply q).2, norm_mul, Circle.norm_coe]; linarith⟩
  fin_cases b
  · simp [(bingTube_apply q).1.2]; linarith
  · simp [(bingTube_apply q).2.2]; linarith

/-- On the core a point is given by a point of the circle. -/
theorem core_values (u : Circle) :
    tubeAngle 2 (u, centre) = 2 * (u : ℂ).re ∧ tubeAngle 4 (u, centre) = 4 * (u : ℂ).re ∧
      tubeOffset (u, centre) = ((u : ℂ).im / 2 : ℝ) := by
  simp [tubeAngle, tubeOffset, centre]; ring_nf

/-- A point of the circle on the real axis is `1` or `-1`. -/
theorem eq_one_or_of_im_eq_zero {u : Circle} (h : (u : ℂ).im = 0) :
    (u : ℂ) = 1 ∨ (u : ℂ) = -1 := by
  have hu := Complex.sq_norm (u : ℂ)
  rw [u.norm_coe, one_pow, Complex.normSq_apply, h, mul_zero, add_zero] at hu
  rcases mul_self_eq_one_iff.1 hu.symm with e | e
  · exact Or.inl (Complex.ext (by simpa using e) (by simpa using h))
  · exact Or.inr (Complex.ext (by simpa using e) (by simpa using h))

/-- The flat elliptical disc that the core of the first piece of the Bing double spans. -/
def bingDisc : Set SolidTorus :=
  {x | ∃ t r : ℝ, (t / 2) ^ 2 + (2 * r) ^ 2 < 1 ∧ x.1 = Circle.exp t ∧ (x.2 : ℂ) = r}

/-- **The clasps.**  The core of the second piece goes through the open disc of the first exactly
at its two ends, one near each end of that disc. -/
theorem bing_clasp (u : Circle) :
    bingTube 1 (u, centre) ∈ bingDisc ↔ (u : ℂ) = 1 ∨ (u : ℂ) = -1 := by
  obtain ⟨-, h1, h2⟩ := bingTube_apply (u, centre)
  obtain ⟨ha, -, ho⟩ := core_values u
  rw [ha] at h1
  rw [ho] at h2
  constructor
  · rintro ⟨t, r, -, -, hr⟩
    rw [h2] at hr
    exact eq_one_or_of_im_eq_zero (by simpa using congrArg Complex.im hr)
  · have hd := Real.pi_gt_d2; have hd' := Real.pi_lt_d2
    rintro (e | e)
    · refine ⟨2 - Real.pi, 0, ?_, ?_, by rw [h2]; simp [e]⟩
      · nlinarith
      · rw [h1, e, Circle.exp_eq_exp]
        exact ⟨1, by simp; ring⟩
    · refine ⟨Real.pi - 2, 0, ?_, ?_, by rw [h2]; simp [e]⟩
      · nlinarith
      · rw [h1, e]
        simp [sub_eq_add_neg]

/-- The flat twisted disc that the core of the Whitehead double spans in the cover. -/
def whiteheadDisc : Set SolidTorus :=
  {x | ∃ t r : ℝ, (t / 4) ^ 2 + (2 * r) ^ 2 < 1 ∧ x.1 = Circle.exp t ∧
    (x.2 : ℂ) = Circle.exp (t / 4) * r}

/-- **The clasp of the Whitehead double.**  Its core goes through its own open disc exactly at
its two ends. -/
theorem whitehead_clasp (u : Circle) :
    whiteheadTube (u, centre) ∈ whiteheadDisc ↔ (u : ℂ) = 1 ∨ (u : ℂ) = -1 := by
  obtain ⟨h1, h2⟩ := whiteheadTube_apply (u, centre)
  obtain ⟨-, ha, ho⟩ := core_values u
  rw [ha] at h1 h2
  rw [ho] at h2
  have hd := Real.pi_gt_d2
  have hd' := Real.pi_lt_d2
  constructor
  · rintro ⟨t, r, hlt, ht, hr⟩
    rw [h1] at ht
    rw [h2] at hr
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ht
    have hx := abs_le.1 (abs_re_im_le_one (u, centre)).1
    have htb : |t| < 4 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (2 * r)]) (by norm_num)
    rw [abs_lt] at htb
    obtain rfl | hm1 : m = 0 ∨ m = 1 ∨ m = -1 := by
      have hlo : (-2 : ℝ) < m := by nlinarith [hx.1]
      have hhi : (m : ℝ) < 2 := by nlinarith [hx.2]
      norm_cast at hlo hhi; omega
    · exfalso
      simp only [Int.cast_zero, zero_mul, add_zero] at hm
      rw [hm] at hr
      have hr' : (u : ℂ).im / 2 = r :=
        Complex.ofReal_inj.1 (mul_left_cancel₀ (Circle.coe_ne_zero _) hr)
      have hu := Complex.sq_norm (u : ℂ)
      rw [u.norm_coe, one_pow, Complex.normSq_apply] at hu
      rw [← hm, ← hr'] at hlt
      nlinarith
    · refine eq_one_or_of_im_eq_zero ?_
      rw [show 4 * (u : ℂ).re / 4 = t / 4 + m * (Real.pi / 2) by linarith, Circle.exp_add,
        Circle.coe_mul, mul_assoc] at hr
      have h := congrArg Complex.re (mul_left_cancel₀ (Circle.coe_ne_zero _) hr)
      have h' := congrArg Complex.im (mul_left_cancel₀ (Circle.coe_ne_zero _) hr)
      rw [Circle.coe_exp] at h h'
      rcases hm1 with rfl | rfl <;>
        simp [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I] at h h' <;> linarith
  · rintro (e | e)
    · refine ⟨4 - 2 * Real.pi, 0, by nlinarith, ?_, by rw [h2]; simp [e]⟩
      rw [h1, e, Circle.exp_eq_exp]
      exact ⟨1, by simp⟩
    · refine ⟨2 * Real.pi - 4, 0, by nlinarith, ?_, by rw [h2]; simp [e]⟩
      rw [h1, e, Circle.exp_eq_exp]
      exact ⟨-1, by simp; ring⟩

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A single parallel copy is the whole solid torus. -/
theorem parallelCopy_one (i : Fin 1) : parallelCopy 1 i = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun q => Prod.ext rfl (Subtype.ext ?_)
  fin_cases i
  simp [parallelCopy]

/-- A reflection is an involution that keeps the distance from the core. -/
theorem reflection_spec (b : Bool) (q : SolidTorus) :
    reflection b (reflection b q) = q ∧ ‖((reflection b q).2 : ℂ)‖ = ‖(q.2 : ℂ)‖ := by
  cases b
  · simp [reflection]
  · simp only [reflection, if_true]
    exact ⟨Prod.ext rfl (Subtype.ext (by simp)), by simp⟩

theorem isEmbedding_reflection (b : Bool) : IsEmbedding (reflection b) :=
  ((reflection b).continuous.isClosedEmbedding fun q q' h => by
    rw [← (reflection_spec b q).1, h, (reflection_spec b q').1]).isEmbedding

/-- The plain standard pairs are doubles. -/
theorem standard_isDouble :
    IsBingDouble univ (range (bingTube 0) ∪ range (bingTube 1)) ∧
      IsWhiteheadDouble univ (range whiteheadTube) := by
  refine ⟨⟨1, id, one_pos, IsEmbedding.id, range_id, ?_⟩,
    ⟨1, id, fun _ => false, one_pos, IsEmbedding.id, range_id, ?_⟩⟩
  · ext x; simp [parallelCopy_one, Fin.exists_fin_two]
  · ext x; simp [parallelCopy_one, reflection]

/-- With one copy the ramified notions give the plain doubles back. -/
theorem double_one {f : SolidTorus → X} (hf : IsEmbedding f) (s : Fin 1 → Bool) :
    (f '' ⋃ i : Fin 1, ⋃ b, range ((parallelCopy 1 i).comp (bingTube b)) =
        f '' (range (bingTube 0) ∪ range (bingTube 1))) ∧
      ∃ g : SolidTorus → X, IsEmbedding g ∧ range g = range f ∧
        f '' (⋃ i : Fin 1, range ((parallelCopy 1 i).comp ((reflection (s i)).comp whiteheadTube)))
          = g '' range whiteheadTube := by
  refine ⟨?_, f ∘ reflection (s 0), hf.comp (isEmbedding_reflection _),
    Function.Surjective.range_comp (fun q => ⟨_, (reflection_spec (s 0) q).1⟩) _, ?_⟩
  · congr 1; ext x; simp [parallelCopy_one, Fin.exists_fin_two]
  · simp only [ciSup_unique, iUnion, Fin.default_eq_zero]; rw [parallelCopy_one]
    simp [Function.comp_def, ← range_comp]

/-- The pieces in different copies are disjoint, and each lies in the inside. -/
theorem parallelCopy_pieces {n : ℕ} (i : Fin n) {q : SolidTorus} (hq : ‖(q.2 : ℂ)‖ < 1) :
    ‖((parallelCopy n i q).2 : ℂ)‖ < 1 ∧ Function.Injective (parallelCopy n i) ∧
      ∀ j (q' : SolidTorus), ‖(q'.2 : ℂ)‖ < 1 → parallelCopy n i q = parallelCopy n j q' →
        i = j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt i.isLt
  refine ⟨?_, fun a b h => ?_, fun j q' hq' h => ?_⟩
  · have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real, norm_div, norm_div, Complex.norm_natCast, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hn, ← add_div, div_lt_one hn]
    have : |2 * (i : ℝ) + 1 - n| ≤ n - 1 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  · have h2 := congrArg (fun x : SolidTorus => (x.2 : ℂ)) h
    simp [parallelCopy] at h2
    rw [div_left_inj' (by exact_mod_cast hn.ne')] at h2
    refine Prod.ext ?_ (Subtype.ext h2)
    simpa [parallelCopy] using congrArg Prod.fst h
  · have h2 := congrArg (fun x : SolidTorus => (x.2 : ℂ).re) h
    simp [parallelCopy] at h2
    field_simp at h2
    have a := abs_le.1 (Complex.abs_re_le_norm (q.2 : ℂ))
    have b := abs_le.1 (Complex.abs_re_le_norm (q'.2 : ℂ))
    have hlo : ((i : ℕ) : ℝ) < (j : ℕ) + 1 := by linarith
    have hhi : ((j : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith
    norm_cast at hlo hhi
    exact Fin.ext (by omega)

/-- An embedding carries doubles to doubles. -/
theorem isDouble_image {g : X → Y} (hg : IsEmbedding g) {T S : Set X} :
    (IsBingDouble T S → IsBingDouble (g '' T) (g '' S)) ∧
      (IsWhiteheadDouble T S → IsWhiteheadDouble (g '' T) (g '' S)) := by
  constructor
  · rintro ⟨n, f, hn, hf, rfl, rfl⟩
    exact ⟨n, g ∘ f, hn, hg.comp hf, range_comp g f, (image_comp g f _).symm⟩
  · rintro ⟨n, f, s, hn, hf, rfl, rfl⟩
    exact ⟨n, g ∘ f, s, hn, hg.comp hf, range_comp g f, (image_comp g f _).symm⟩

instance : ConnectedSpace SolidTorus :=
  haveI : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  haveI : ConnectedSpace (closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1
      ((convex_closedBall 0 1).isConnected ⟨0, by simp⟩)
  inferInstance

/-- A finite disjoint family of at least two nonempty compact sets has no connected union. -/
theorem not_isPreconnected_iUnion {ι : Type*} [Finite ι] {K : ι → Set X} [T2Space X]
    (hK : ∀ i, IsCompact (K i)) (hne : ∀ i, (K i).Nonempty)
    (hd : Pairwise fun i j => Disjoint (K i) (K j)) {i j : ι} (hij : i ≠ j) :
    ¬ IsPreconnected (⋃ i, K i) := fun h => by
  obtain ⟨x, hx⟩ := hne i
  obtain ⟨y, hy⟩ := hne j
  obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 h (K i) (⋃ k : {k // k ≠ i}, K k)
    (hK i).isClosed (isClosed_iUnion_of_finite fun k => (hK k).isClosed)
    (fun z hz => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hz
      rcases eq_or_ne k i with rfl | hne'
      · exact Or.inl hk
      · exact Or.inr (mem_iUnion.2 ⟨⟨k, hne'⟩, hk⟩))
    ⟨x, mem_iUnion.2 ⟨i, hx⟩, hx⟩
    ⟨y, mem_iUnion.2 ⟨j, hy⟩, mem_iUnion.2 ⟨⟨j, hij.symm⟩, hy⟩⟩
  obtain ⟨⟨k, hk⟩, hzk⟩ := mem_iUnion.1 hz2
  exact disjoint_left.1 (hd hk.symm) hz1 hzk

/-- A Bing double is never connected, and neither is a Whitehead double in two copies; so the
plain Whitehead double is no Bing double and no doubly ramified one. -/
theorem not_isPreconnected_double {T S : Set X} :
    (IsBingDouble T S → ¬ IsPreconnected S) ∧
      ∀ s : Fin 2 → Bool, ¬ IsPreconnected
        (⋃ i : Fin 2, range ((parallelCopy 2 i).comp ((reflection (s i)).comp whiteheadTube))) := by
  refine ⟨?_, fun s => not_isPreconnected_iUnion (i := 0) (j := 1)
    (fun i => isCompact_range (ContinuousMap.continuous _))
    (fun i => ⟨_, mem_range_self (1, centre)⟩) ?_ (by decide)⟩
  · rintro ⟨n, f, hn, hf, -, rfl⟩ hc
    rw [hf.isInducing.isPreconnected_image,
      ← iUnion_prod' fun p : Fin n × Fin 2 =>
        range ((parallelCopy n p.1).comp (bingTube p.2))] at hc
    refine not_isPreconnected_iUnion
      (K := fun p : Fin n × Fin 2 => range ((parallelCopy n p.1).comp (bingTube p.2)))
      (i := (⟨0, hn⟩, 0)) (j := (⟨0, hn⟩, 1))
      (fun p => isCompact_range (ContinuousMap.continuous _))
      (fun p => ⟨_, mem_range_self (1, centre)⟩) ?_ (by simp) hc
    rintro ⟨i, a⟩ ⟨j, b⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨q', h⟩
    obtain ⟨-, hinj, hij⟩ := parallelCopy_pieces i ((tubes_interior q).1 a)
    obtain rfl := hij j _ ((tubes_interior q').1 b) h.symm
    have := hinj h
    fin_cases a <;> fin_cases b <;>
      first
        | exact hne rfl
        | exact disjoint_left.1 disjoint_bingTube ⟨q', this⟩ (mem_range_self q)
        | exact disjoint_left.1 disjoint_bingTube (mem_range_self q) ⟨q', this⟩
  · intro i j hne
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨q', h⟩
    have hlt : ∀ (b : Bool) (q : SolidTorus), ‖((reflection b (whiteheadTube q)).2 : ℂ)‖ < 1 :=
      fun b q => (reflection_spec b _).2.trans_lt (tubes_interior q).2
    exact hne ((parallelCopy_pieces i (hlt _ q)).2.2 j _ (hlt _ q') h.symm)

/-- A double lies in its solid torus, is not empty and is not the whole of it. -/
theorem double_subset {T S : Set X} (h : IsBingDouble T S ∨ IsWhiteheadDouble T S) :
    S ⊆ T ∧ S.Nonempty ∧ S ≠ T := by
  have key : ∀ (f : SolidTorus → X), Function.Injective f → ∀ A : Set SolidTorus, A.Nonempty →
      (∀ x ∈ A, ‖(x.2 : ℂ)‖ < 1) →
        f '' A ⊆ range f ∧ (f '' A).Nonempty ∧ f '' A ≠ range f := fun f hf A hne hA => by
    refine ⟨image_subset_range _ _, hne.image f, fun he => ?_⟩
    obtain ⟨x, hx, hfx⟩ := he.superset (mem_range_self (1, ⟨1, by simp⟩))
    exact (hA x hx).ne (by rw [hf hfx]; simp)
  rcases h with ⟨n, f, hn, hf, rfl, rfl⟩ | ⟨n, f, s, hn, hf, rfl, rfl⟩
  · refine key f hf.injective _ ⟨_, mem_iUnion.2 ⟨⟨0, hn⟩, mem_iUnion.2 ⟨0,
      mem_range_self (1, centre)⟩⟩⟩ ?_
    simp only [mem_iUnion]
    rintro _ ⟨i, b, q, rfl⟩
    exact (parallelCopy_pieces i ((tubes_interior q).1 b)).1
  · refine key f hf.injective _ ⟨_, mem_iUnion.2 ⟨⟨0, hn⟩, mem_range_self (1, centre)⟩⟩ ?_
    simp only [mem_iUnion]
    rintro _ ⟨i, q, rfl⟩
    exact (parallelCopy_pieces i ((reflection_spec _ _).2.trans_lt (tubes_interior q).2)).1

/-- The standard pieces inside one solid torus for a letter of a word. -/
noncomputable def children (b : Bool) : Set C(SolidTorus, SolidTorus) :=
  if b then {whiteheadTube} else range bingTube

/-- The pieces of the stages of the standard sequence of a word. -/
noncomputable def pieces (w : ℕ → Bool) : ℕ → Set C(SolidTorus, SolidTorus)
  | 0 => {ContinuousMap.id _}
  | k + 1 => ⋃ f ∈ pieces w k, (fun c => f.comp c) '' children (w k)

/-- The stage made of the pieces. -/
noncomputable def stage (w : ℕ → Bool) (k : ℕ) : Set SolidTorus :=
  ⋃ f ∈ pieces w k, range f

theorem children_spec (b : Bool) :
    (children b).Finite ∧ (∀ c ∈ children b, IsEmbedding c) ∧
      (children b).Pairwise fun c c' => Disjoint (range c) (range c') := by
  cases b
  · simp only [children, Bool.false_eq_true, if_false]
    refine ⟨finite_range _, forall_mem_range.2 isEmbedding_bingTube, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hne | exact disjoint_bingTube | exact disjoint_bingTube.symm
  · simp [children, isEmbedding_whiteheadTube]

theorem pieces_spec (w : ℕ → Bool) : ∀ k,
    (pieces w k).Finite ∧ (∀ f ∈ pieces w k, IsEmbedding f) ∧
      (pieces w k).Pairwise fun f g => Disjoint (range f) (range g)
  | 0 => ⟨finite_singleton _, fun f hf => by
      rw [mem_singleton_iff.1 hf]; exact IsEmbedding.id, pairwise_singleton _ _⟩
  | k + 1 => by
    obtain ⟨h₁, h₂, h₃⟩ := pieces_spec w k
    obtain ⟨c₁, c₂, c₃⟩ := children_spec (w k)
    refine ⟨h₁.biUnion fun f _ => c₁.image _, ?_, ?_⟩
    · simp only [pieces, mem_iUnion₂]
      rintro _ ⟨f, hf, c, hc, rfl⟩
      exact (h₂ f hf).comp (c₂ c hc)
    · simp only [pieces]
      rintro a ha a' ha' hne
      obtain ⟨f, hf, c, hc, rfl⟩ := mem_iUnion₂.1 ha
      obtain ⟨f', hf', c', hc', rfl⟩ := mem_iUnion₂.1 ha'
      rcases eq_or_ne f f' with rfl | hff
      · simp only [ContinuousMap.coe_comp, range_comp]
        exact disjoint_image_of_injective (h₂ f hf).injective
          (c₃ hc hc' fun e => hne (by rw [e]))
      · simp only [ContinuousMap.coe_comp]
        exact (h₃ hf hf' hff).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)

theorem connectedComponentIn_stage (w : ℕ → Bool) (k : ℕ) {f : C(SolidTorus, SolidTorus)}
    (hf : f ∈ pieces w k) {x : SolidTorus} (hx : x ∈ range f) :
    connectedComponentIn (stage w k) x = range f := by
  obtain ⟨hfin, -, hdis⟩ := pieces_spec w k
  refine Subset.antisymm ?_ ((isPreconnected_range f.continuous).subset_connectedComponentIn hx
    (subset_biUnion_of_mem (u := fun g : C(SolidTorus, SolidTorus) => range g) hf))
  have hxs : x ∈ stage w k := mem_biUnion hf hx
  have hrest : IsClosed (⋃ g ∈ pieces w k \ {f}, range g) :=
    hfin.sdiff.isClosed_biUnion fun g _ => (isCompact_range g.continuous).isClosed
  have hsub : connectedComponentIn (stage w k) x ⊆
      range f ∪ ⋃ g ∈ pieces w k \ {f}, range g := fun y hy => by
    obtain ⟨g, hg, hy'⟩ := mem_iUnion₂.1 (connectedComponentIn_subset _ _ hy)
    rcases eq_or_ne g f with rfl | hne
    · exact Or.inl hy'
    · exact Or.inr (mem_biUnion ⟨hg, hne⟩ hy')
  have hd : Disjoint (range f) (⋃ g ∈ pieces w k \ {f}, range g) := by
    simp only [disjoint_iUnion_right]
    exact fun g hg => hdis hf hg.1 (Ne.symm hg.2)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (isCompact_range f.continuous).isClosed hrest hsub
    (by rw [hd.inter_eq, inter_empty])).resolve_right fun h => ?_
  exact disjoint_left.1 hd hx (h (mem_connectedComponentIn hxs))

/-- **Existence.**  Every word has a mixed defining sequence in the solid torus. -/
theorem exists_mixed (w : ℕ → Bool) :
    ∃ T : ℕ → Set SolidTorus, IsMixedBingWhitehead w T ∧ T 0 = univ := by
  refine ⟨stage w, ⟨⟨id, IsEmbedding.id, by simp [stage, pieces]⟩, ?_, ?_⟩,
    by simp [stage, pieces]⟩
  · refine antitone_nat_of_succ_le fun k y hy => ?_
    obtain ⟨a, ha, hy'⟩ := mem_iUnion₂.1 hy
    simp only [pieces] at ha
    obtain ⟨f, hf, c, -, rfl⟩ := mem_iUnion₂.1 ha
    exact mem_biUnion hf (range_comp_subset_range _ _ hy')
  intro k x hx
  obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1 hx
  obtain ⟨-, hemb, hdis⟩ := pieces_spec w k
  have hnext : range f ∩ stage w (k + 1) = f '' ⋃ c ∈ children (w k), range c := by
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hy, hy'⟩
      obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 hy'
      simp only [pieces] at ha
      obtain ⟨g, hg, c, hc, rfl⟩ := mem_iUnion₂.1 ha
      obtain rfl : g = f := by
        by_contra hne
        exact disjoint_left.1 (hdis hg hf hne) (range_comp_subset_range _ _ hya) hy
      obtain ⟨q, rfl⟩ := hya
      exact ⟨c q, mem_biUnion hc (mem_range_self q), rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨c, hc, q, rfl⟩ := mem_iUnion₂.1 hz
      refine ⟨mem_range_self _, mem_biUnion (x := f.comp c) ?_ ⟨q, rfl⟩⟩
      simp only [pieces]
      exact mem_biUnion hf (mem_image_of_mem _ hc)
  rw [connectedComponentIn_stage w k hf hxf, hnext]
  cases hw : w k
  · refine ⟨1, f, one_pos, hemb f hf, rfl, congrArg (f '' ·) ?_⟩
    ext z
    simp [children, parallelCopy_one, Fin.exists_fin_two]
  · refine ⟨1, f, fun _ => false, one_pos, hemb f hf, rfl, congrArg (f '' ·) ?_⟩
    ext z
    simp [children, parallelCopy_one, reflection]

/-- The first letter shows: if the first stage is connected, it came from a Whitehead double. -/
theorem first_letter {w : ℕ → Bool} {T : ℕ → Set X}
    (h : IsMixedBingWhitehead w T) (hc : IsPreconnected (T 1)) : w 0 = true := by
  obtain ⟨f, hf, hT⟩ := h.zero
  have hx : f (1, centre) ∈ T 0 := hT ▸ mem_range_self _
  have hC : connectedComponentIn (T 0) (f (1, centre)) = T 0 :=
    (hT ▸ isPreconnected_range hf.continuous).connectedComponentIn hx
  have a := h.step 0 _ hx
  rw [hC, inter_eq_right.2 (h.antitone (Nat.zero_le _))] at a
  cases hw : w 0
  · simp only [hw, Bool.false_eq_true, if_false] at a
    exact (not_isPreconnected_double.1 a hc).elim
  · rfl

/-- The stages of a sequence stay in the first solid torus, and each shrinks strictly. -/
theorem stages {w : ℕ → Bool} {T : ℕ → Set X} (h : IsMixedBingWhitehead w T) (k : ℕ) :
    T k ⊆ T 0 ∧ ∀ x ∈ T k, ¬ connectedComponentIn (T k) x ⊆ T (k + 1) := by
  refine ⟨h.antitone (Nat.zero_le k), fun x hx hsub => ?_⟩
  have := h.step k x hx
  cases hw : w k <;> simp only [hw, Bool.false_eq_true, if_false, if_true] at this
  · exact (double_subset (Or.inl this)).2.2 (inter_eq_left.2 hsub)
  · exact (double_subset (Or.inr this)).2.2 (inter_eq_left.2 hsub)

/-- The elements partition the space, and outside the intersection they are points. -/
theorem mixedElement_partition (T : ℕ → Set X) (x y : X) :
    x ∈ mixedElement T x ∧ (y ∈ mixedElement T x → mixedElement T y = mixedElement T x) ∧
      (x ∉ ⋂ k, T k → mixedElement T x = {x}) := by
  refine ⟨mem_insert _ _, ?_, fun h => ?_⟩
  · rintro (rfl | hy)
    · rfl
    · have hx : x ∈ ⋂ k, T k :=
        connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
      simp only [mixedElement, ← connectedComponentIn_eq hy]
      rw [insert_eq_of_mem hy, insert_eq_of_mem (mem_connectedComponentIn hx)]
  · simp [mixedElement, connectedComponentIn_eq_empty h]

/-- For two constant stages the elements are the components: the two pieces of a Bing double give
two elements. -/
theorem mixedElement_bing :
    mixedElement (fun _ => range (bingTube 0) ∪ range (bingTube 1)) (bingTube 0 (1, centre)) =
      range (bingTube 0) := by
  have h := connectedComponentIn_stage (fun _ => false) 1
    (f := (ContinuousMap.id SolidTorus).comp (bingTube 0))
    (by simp [pieces, children]) (mem_range_self (1, centre))
  have hs : stage (fun _ => false) 1 = range (bingTube 0) ∪ range (bingTube 1) := by
    ext z; simp [stage, pieces, children, Fin.exists_fin_two]
  rw [hs] at h
  simp only [mixedElement, iInter_const]
  simp only [ContinuousMap.id_comp] at h
  rw [h, insert_eq_of_mem (mem_range_self _)]

end TopologicalFour.BingWhiteheadTest
