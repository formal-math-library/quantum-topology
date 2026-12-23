/-
Balls of the thickened plane that miss the line over a puncture.
-/
import Canon.Lemmas.Skein.RibbonGrid
import Canon.Lemmas.Skein.SqrtSign
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Balls that miss the line over a puncture

The vector from a puncture to a point of the plane, read as a complex number, has a continuous
square root on each ball of the thickened plane that misses the line over the puncture, and none
on a set with a loop around that line.  So no such ball contains such a loop.

## Main results

* `Skein.RogerYang.PuncturedBall.hasSqrtOn_ball`, `not_hasSqrtOn_of_loop`: the two halves.
* `Skein.RogerYang.PuncturedBall.planeCover_loop_mem`, `loop_turns`: a closed set outside which the
  two smoothings of the curl agree contains a loop around a point `middle` between their arcs.
* `Skein.RogerYang.PuncturedBall.links_miss_middle`: the curl and its smoothings miss that point.
-/

open Set Real SqrtSection

noncomputable section

namespace Skein.RogerYang.PuncturedBall

/-- The vector from `v` to the plane point below `x`, as a complex number. -/
def offset (v : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2) × ℝ) : ℂ :=
  x.1 0 + x.1 1 * Complex.I - (v 0 + v 1 * Complex.I)

/-- The vector vanishes on the line over `v` only. -/
theorem eq_of_offset_eq_zero {v : EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : offset v x = 0) : x.1 = v := by
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  ext i
  fin_cases i
  · simpa [offset, sub_eq_zero] using h0
  · simpa [offset, sub_eq_zero] using h1

/-- The vector depends continuously on the point. -/
theorem continuous_offset (v : EuclideanSpace ℝ (Fin 2)) : Continuous (offset v) := by
  unfold offset
  fun_prop

/-- On a ball that misses the line over `v` the vector has a continuous square root. -/
theorem hasSqrtOn_ball {v : EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ} (hφ : Continuous φ)
    (hinj : InjOn φ standardBall) (hv : ∀ p ∈ standardBall, (φ p).1 ≠ v) :
    HasSqrtOn (offset v) (φ '' standardBall) := by
  let ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => WithLp.toLp 2 fun k => max (-3) (min 3 (p k))
  have hb : ∀ p, ρ p ∈ standardBall := fun p k =>
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hρ : EqOn (φ ∘ ρ) φ standardBall := fun p hp => congrArg φ (by
    ext k
    simp [ρ, (abs_le.1 (hp k)).1, (abs_le.1 (hp k)).2])
  rw [← hρ.image_eq]
  exact hasSqrtOn_image (continuous_offset v) (hφ.comp (by fun_prop : Continuous ρ))
    (fun p hp => hv _ (hb p) (eq_of_offset_eq_zero hp)) isCompact_standardBall
    (hinj.congr hρ.symm)

/-- A function has no continuous square root on a set with a loop along which it turns once
around the origin. -/
theorem not_hasSqrtOn_of_loop {M : Type*} [TopologicalSpace M] {u : M → ℂ} (hu : Continuous u)
    {Y : Set M} {c : ℝ → M} (hc : Continuous c) (hY : ∀ t, c t ∈ Y) (hp : c (2 * π) = c 0) {k : ℂ}
    (hk : ∀ t : ℝ, 0 < (k * u (c t) * Complex.exp (-(t * Complex.I))).re) : ¬ HasSqrtOn u Y := by
  rintro ⟨σ, hσ, hσ2⟩
  let q : ℝ → ℂ := fun t => k * u (c t) * Complex.exp (-(t * Complex.I))
  have hq : Continuous fun t => q t ^ (2⁻¹ : ℂ) :=
    Continuous.cpow (by fun_prop) continuous_const fun t => .inl (hk t)
  have hq2 : ∀ z : ℂ, (z ^ (2⁻¹ : ℂ)) ^ 2 = z := fun z =>
    mod_cast Complex.cpow_nat_inv_pow z two_ne_zero
  obtain ⟨η, hη, h⟩ := IsSqrtOn.exists_sign (u := fun t => k * u (c t)) (Y := univ)
    (σ := fun t => k ^ (2⁻¹ : ℂ) * σ (c t))
    (σ' := fun t : ℝ => Complex.exp (t / 2 * Complex.I) * q t ^ (2⁻¹ : ℂ))
    ⟨(continuous_const.mul (hσ.comp_continuous hc hY)).continuousOn, fun t _ => by
      rw [mul_pow, hq2, hσ2 _ (hY t)]⟩
    ⟨((by fun_prop : Continuous fun t : ℝ => Complex.exp (t / 2 * Complex.I)).mul hq).continuousOn,
      fun t _ => by
        rw [mul_pow, hq2, ← Complex.exp_nat_mul, mul_comm, mul_assoc, ← Complex.exp_add]
        ring_nf
        simp⟩
    isPreconnected_univ fun t _ h0 => by simpa [h0] using hk t
  have hq0 : q (2 * π) = q 0 := by simp [q, hp, Complex.exp_neg]
  have h0 : q 0 ^ (2⁻¹ : ℂ) ≠ 0 := fun h0 => by
    have h1 : 0 < (q 0).re := hk 0
    rw [← hq2 (q 0), h0] at h1
    simp at h1
  have h1 := (h (mem_univ (2 * π))).symm.trans
    ((congrArg (fun x => k ^ (2⁻¹ : ℂ) * σ x) hp).trans (h (mem_univ 0)))
  rcases hη with rfl | rfl <;> simp [hq0, Complex.exp_pi_mul_I] at h1
  · exact h0 (neg_eq_self.1 h1)
  · exact h0 (self_eq_neg.1 h1)

/-- Twice a number, cut off at `±√2`. -/
def side (x : ℝ) : ℝ :=
  max (-√2) (min √2 (2 * x))

/-- The first coordinate of the square with two corners on each smoothing. -/
def arcs (P M : ℝ) : ℝ :=
  P * smoothAbs M / √2

/-- The loop along the four arcs of the two smoothings of a crossing. -/
def loop (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(arcs (side (cos t)) (side (sin t)) - arcs (side (sin t)) (side (cos t))) / 2,
    (arcs (side (cos t)) (side (sin t)) + arcs (side (sin t)) (side (cos t))) / 2, 0]

/-- The cut-off number lies in `[-√2, √2]`. -/
theorem side_sq_le (x : ℝ) : side x ^ 2 ≤ 2 := by
  have h : |side x| ≤ |√2| := (abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self (sqrt_nonneg 2))
    (min_le_left _ _)⟩).trans (le_abs_self _)
  simpa using sq_le_sq.2 h

/-- The cut-off number is at least `√2` times the number. -/
theorem le_side_mul_self {x : ℝ} (hx : x ^ 2 ≤ 1) : √2 * x ^ 2 ≤ side x * x := by
  have h2 : (0 : ℝ) ≤ √2 := sqrt_nonneg 2
  have h22 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  have h3 : √2 ≤ 2 := by nlinarith
  have h4 := abs_le.1 ((sq_le_one_iff_abs_le_one x).1 hx)
  unfold side
  rcases max_cases (-√2) (min √2 (2 * x)) with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;>
    rcases min_cases √2 (2 * x) with ⟨e', h'⟩ | ⟨e', h'⟩ <;> rw [e'] at h <;> (try rw [e']) <;>
    nlinarith

/-- Small numbers are not cut off. -/
theorem side_sq_lt {x : ℝ} (h : x ^ 2 < 1 / 2) : side x ^ 2 < 2 := by
  have h1 : |2 * x| < √2 := lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  rw [side, min_eq_right h3.le, max_eq_right h2.le]
  linarith

/-- Large numbers are cut off. -/
theorem side_sq_eq {x : ℝ} (h : 1 / 2 < x ^ 2) : side x ^ 2 = 2 := by
  have h1 : √2 < |2 * x| := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt zero_le_two (by linarith)
  rcases lt_abs.1 h1 with h2 | h2
  · rw [side, min_eq_left h2.le, max_eq_right (neg_le_self (sqrt_nonneg 2))]
    simp
  · have h3 : 2 * x < -√2 := by linarith
    rw [side, min_eq_right (h3.le.trans (neg_le_self (sqrt_nonneg 2))), max_eq_left h3.le]
    simp

/-- Where the rounded absolute value is rounded it exceeds the absolute value. -/
theorem abs_lt_smoothAbs {u : ℝ} (h : u ^ 2 < 2) : |u| < smoothAbs u := by
  refine abs_lt_of_sq_lt_sq ?_ (smoothAbs_pos u).le
  rw [sq (smoothAbs u), smoothAbs_mul_self, sq]
  exact lt_add_of_pos_right _ (smoothTransition.pos_of_pos (by linarith [sq u]))

/-- On a side of the square the point lies on the arc of one smoothing only. -/
theorem arcs_of_side {P M : ℝ} (hP : P ^ 2 = 2) (hM : M ^ 2 < 2) :
    |arcs P M| = smoothAbs (arcs M P) ∧ |arcs M P| ≠ smoothAbs (arcs P M) := by
  have h2 : √2 ≠ 0 := by simp
  have h : |P| = √2 := by rw [← sqrt_sq_eq_abs, hP]
  have e : arcs M P = M := by
    rw [arcs, smoothAbs_eq_abs (by rw [← sq, hP]), h, mul_div_cancel_right₀ _ h2]
  have e' : |arcs P M| = smoothAbs M := by
    rw [arcs, abs_div, abs_mul, h, abs_of_pos (smoothAbs_pos M), abs_of_nonneg (sqrt_nonneg 2),
      mul_div_cancel_left₀ _ h2]
  rw [e]
  exact ⟨e', ((abs_lt_smoothAbs hM).trans_le (e'.ge.trans (abs_le_smoothAbs _))).ne⟩

/-- The coordinates of the loop are small. -/
theorem arcs_sq_le {P M : ℝ} (hP : P ^ 2 ≤ 2) (hM : M ^ 2 ≤ 2) : arcs P M ^ 2 ≤ 3 := by
  have h := smoothAbs_mul_self M
  have h1 := smoothTransition.le_one (2 - M * M)
  have h3 : smoothAbs M ^ 2 ≤ 3 := by nlinarith
  rw [arcs, div_pow, sq_sqrt zero_le_two, div_le_iff₀ two_pos, mul_pow]
  nlinarith [sq_nonneg P, sq_nonneg (smoothAbs M)]

/-- The loop lies in the standard ball. -/
theorem loop_mem_standardBall (t : ℝ) : loop t ∈ standardBall := by
  have ha := abs_le_of_sq_le_sq' ((arcs_sq_le (side_sq_le (cos t)) (side_sq_le (sin t))).trans
    (by norm_num : (3 : ℝ) ≤ 3 ^ 2)) zero_le_three
  have hb := abs_le_of_sq_le_sq' ((arcs_sq_le (side_sq_le (sin t)) (side_sq_le (cos t))).trans
    (by norm_num : (3 : ℝ) ≤ 3 ^ 2)) zero_le_three
  intro k
  refine abs_le.2 ?_
  fin_cases k <;> constructor <;> simp [loop] <;> linarith

/-- The loop in the plane is continuous. -/
theorem continuous_planeCover_loop : Continuous fun t => RibbonCurl.planeCover (loop t) := by
  refine RibbonCurl.contMDiff_split.continuous.comp (Kink.contDiff_cover.continuous.comp ?_)
  have := contDiff_smoothAbs.continuous
  unfold loop arcs side
  fun_prop

/-- A closed set outside which the two smoothings of the curl agree contains the loop. -/
theorem planeCover_loop_mem {B : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hB : IsClosed B)
    (h : (RibbonCurl.zeroLink : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) \ B =
      (RibbonCurl.inftyLink : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) \ B)
    (t : ℝ) : RibbonCurl.planeCover (loop t) ∈ B := by
  have hd : Dense {t : ℝ | cos (2 * t) = 0}ᶜ := by
    refine Countable.dense_compl ℝ ((countable_range fun k : ℤ => (2 * k + 1) * π / 4).mono ?_)
    intro t ht
    obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 ht
    exact ⟨k, by linarith⟩
  refine (hB.preimage continuous_planeCover_loop).closure_subset_iff.2 ?_ (hd t)
  intro t ht
  have h0 : (RibbonCurl.planeCover (loop t) ∈
      (RibbonCurl.zeroLink : Set (EuclideanSpace ℝ (Fin 2) × ℝ))) ↔ _ :=
    (RibbonCurl.isLatticeCover_planeCover.mem_image_iff _ _).trans
      (RibbonCurl.mem_saturation_zeroRibbons_iff_of_mem (loop_mem_standardBall t))
  have h1 : (RibbonCurl.planeCover (loop t) ∈
      (RibbonCurl.inftyLink : Set (EuclideanSpace ℝ (Fin 2) × ℝ))) ↔ _ :=
    (RibbonCurl.isLatticeCover_planeCover.mem_image_iff _ _).trans
      (RibbonCurl.mem_saturation_inftyRibbon_iff_of_mem (loop_mem_standardBall t))
  have ea : loop t 0 + loop t 1 = arcs (side (cos t)) (side (sin t)) := by simp [loop]; ring
  have eb : loop t 1 - loop t 0 = arcs (side (sin t)) (side (cos t)) := by simp [loop]; ring
  have ez : loop t 2 = 0 := rfl
  rw [mem_ofPred_eq, ea, eb, ez] at h0 h1
  by_contra hn
  rw [mem_preimage] at hn
  have h2 := Set.ext_iff.1 h (RibbonCurl.planeCover (loop t))
  rw [mem_sdiff, mem_sdiff, and_iff_left hn, and_iff_left hn, h0, h1] at h2
  simp only [abs_zero, one_div, inv_nonneg, Nat.ofNat_nonneg, true_and] at h2
  have h3 := sin_sq_add_cos_sq t
  have h4 : cos t ^ 2 ≠ 1 / 2 := fun h => ht (by rw [mem_ofPred_eq, cos_two_mul, h]; norm_num)
  rcases h4.lt_or_gt with h4 | h4
  · obtain ⟨h5, h6⟩ := arcs_of_side (side_sq_eq (x := sin t) (by linarith)) (side_sq_lt h4)
    exact h6 (h2.1 h5)
  · obtain ⟨h5, h6⟩ := arcs_of_side (side_sq_eq h4) (side_sq_lt (x := sin t) (by linarith))
    exact h6 (h2.2 h5)

/-- The exponential polar covering in complex coordinates. -/
theorem planeCover_eq_exp (p : EuclideanSpace ℝ (Fin 3)) :
    (↑((RibbonCurl.planeCover p).1 0) + ↑((RibbonCurl.planeCover p).1 1) * Complex.I : ℂ) =
      Complex.exp (↑(π / 96) * (↑(p 0 - p 1) + ↑(p 0 + p 1) * Complex.I)) := by
  have h0 : (RibbonCurl.planeCover p).1 0 = _ := Kink.cover_apply_zero p
  have h1 : (RibbonCurl.planeCover p).1 1 = _ := Kink.cover_apply_one p
  rw [h0, h1, show (↑(π / 96) * (↑(p 0 - p 1) + ↑(p 0 + p 1) * Complex.I) : ℂ) =
      ↑(π / 96 * (p 0 - p 1)) + ↑(π / 96 * (p 0 + p 1)) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_mul_I]
  push_cast
  ring

/-- The point between the arcs of the two smoothings. -/
def middle : EuclideanSpace ℝ (Fin 2) :=
  (RibbonCurl.planeCover !₂[1 / 4, 1 / 4, 0]).1

/-- The loop runs in the direction of the angle. -/
theorem sq_le_arcs_mul (c s : ℝ) (hc : c ^ 2 ≤ 1) : c ^ 2 ≤ arcs (side c) (side s) * c := by
  have h2 : 0 < √2 := by positivity
  rw [arcs, div_mul_eq_mul_div, le_div_iff₀ h2]
  have h := le_side_mul_self hc
  have h0 : 0 ≤ side c * c := le_trans (by positivity) h
  nlinarith [one_le_smoothAbs (side s)]

/-- The loop turns once around the point between the arcs. -/
theorem loop_turns (t : ℝ) :
    0 < ((Complex.exp (↑(π / 96) * (2⁻¹ * Complex.I)) * (↑(π / 96) * Complex.I))⁻¹ *
      offset middle (RibbonCurl.planeCover (loop t)) * Complex.exp (-(t * Complex.I))).re := by
  set κ : ℝ := π / 96 with hκ
  set a := arcs (side (cos t)) (side (sin t)) with ha
  set b := arcs (side (sin t)) (side (cos t)) with hb
  have ea : loop t 0 + loop t 1 = a := by simp [loop, ← ha, ← hb]; ring
  have eb : loop t 0 - loop t 1 = -b := by simp [loop, ← ha, ← hb]; ring
  let w : ℂ := ↑(a - 1 / 2) + ↑b * Complex.I
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ * 8 < 1 / 2 := by linarith [pi_lt_d2]
  have hκI : (κ * Complex.I : ℂ) ≠ 0 := by simp [hκ0.ne']
  have ho : offset middle (RibbonCurl.planeCover (loop t)) =
      Complex.exp (κ * (2⁻¹ * Complex.I)) * (Complex.exp (κ * Complex.I * w) - 1) := by
    have e1 := planeCover_eq_exp (loop t)
    have e2 := planeCover_eq_exp !₂[1 / 4, 1 / 4, 0]
    rw [ea, eb, ← hκ] at e1
    rw [← hκ] at e2
    refine (congrArg₂ (· - ·) e1 e2).trans ?_
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    · simp only [w]
      push_cast
      linear_combination (-(κ : ℂ) * b) * Complex.I_sq
    · norm_num
  set x : ℂ := κ * Complex.I * w
  set z : ℂ := Complex.exp (-(t * Complex.I)) with hz
  have hz1 : ‖z‖ = 1 := by rw [hz, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hc := sin_sq_add_cos_sq t
  have hca := sq_le_arcs_mul (cos t) (sin t) (by nlinarith)
  have hsb := sq_le_arcs_mul (sin t) (cos t) (by nlinarith)
  have ha3 : a ^ 2 ≤ 3 := arcs_sq_le (side_sq_le _) (side_sq_le _)
  have hb3 : b ^ 2 ≤ 3 := arcs_sq_le (side_sq_le _) (side_sq_le _)
  have hw : ‖w‖ ^ 2 ≤ 8 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    nlinarith
  have hx : ‖x‖ = κ * ‖w‖ := by simp [x, abs_of_pos hκ0]
  have hre : 1 / 2 ≤ (w * z).re := by
    have : (w * z).re = (a - 1 / 2) * cos t + b * sin t := by
      rw [hz, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, cos_neg, sin_neg]
      simp [w, -Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [this]
    nlinarith [cos_le_one t]
  have hr := Complex.norm_exp_sub_one_sub_id_le (x := x) (by rw [hx]; nlinarith [norm_nonneg w])
  have he : ‖(κ * Complex.I)⁻¹ * (Complex.exp x - 1 - x) * z‖ < 1 / 2 := by
    rw [norm_mul, hz1, mul_one, norm_mul, norm_inv, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, norm_of_nonneg hκ0.le, inv_mul_lt_iff₀ hκ0]
    calc _ ≤ ‖x‖ ^ 2 := hr
      _ = κ * (κ * ‖w‖ ^ 2) := by rw [hx]; ring
      _ ≤ κ * (κ * 8) := by gcongr
      _ < κ * (1 / 2) := by gcongr
  have hs : (Complex.exp (κ * (2⁻¹ * Complex.I)) * (κ * Complex.I))⁻¹ *
      (Complex.exp (κ * (2⁻¹ * Complex.I)) * (Complex.exp x - 1)) * z =
        w * z + (κ * Complex.I)⁻¹ * (Complex.exp x - 1 - x) * z := by
    rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul,
      ← inv_mul_cancel_left₀ hκI w]
    ring
  rw [ho, hs, Complex.add_re]
  linarith [(abs_le.1 (Complex.abs_re_le_norm ((κ * Complex.I)⁻¹ * (Complex.exp x - 1 - x) * z))).1]

/-- A point of the curl or a smoothing over the point between the arcs comes from a point over
`(1/4, 1/4)`. -/
theorem exists_mem_saturation {S : Set (EuclideanSpace ℝ (Fin 3))}
    {x : EuclideanSpace ℝ (Fin 2) × ℝ} (hx : x ∈ RibbonCurl.planeCover '' S) (h : x.1 = middle) :
    ∃ z : ℝ, !₂[1 / 4, 1 / 4, z] ∈ saturation Kink.lattice S := by
  obtain ⟨q, hq, rfl⟩ := hx
  refine ⟨q 2, (RibbonCurl.isLatticeCover_planeCover.mem_image_iff _ _).1 ⟨q, hq, ?_⟩⟩
  refine Prod.ext (h.trans ?_) ?_
  · simp [middle, RibbonCurl.planeCover, RibbonCurl.split, Kink.cover]
  · simp [RibbonCurl.planeCover, RibbonCurl.split, Kink.cover]

/-- The curl and its smoothings have no point over the point between the arcs. -/
theorem links_miss_middle :
    (∀ x ∈ (RibbonCurl.curlLink : Set (EuclideanSpace ℝ (Fin 2) × ℝ)), x.1 ≠ middle) ∧
    (∀ x ∈ (RibbonCurl.zeroLink : Set (EuclideanSpace ℝ (Fin 2) × ℝ)), x.1 ≠ middle) ∧
    ∀ x ∈ (RibbonCurl.inftyLink : Set (EuclideanSpace ℝ (Fin 2) × ℝ)), x.1 ≠ middle := by
  have hz : Kink.zig (1 / 4 + 1 / 4) = 1 / 2 := by
    rw [Kink.zig_of_abs_le] <;> norm_num [abs_of_pos]
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx h => ?_⟩ <;>
    obtain ⟨z, hm⟩ := exists_mem_saturation hx h
  · obtain ⟨ε, hε, h1, -⟩ := (RibbonCurl.mem_saturation_curlBand_iff _).1 hm
    change 1 / 4 - 1 / 4 = ε * Kink.zig (1 / 4 + 1 / 4) at h1
    rw [hz] at h1
    rcases hε with rfl | rfl <;> norm_num at h1
  · have h1 := ((RibbonCurl.mem_saturation_zeroRibbons_iff _).1 hm).2
    change |1 / 4 - 1 / 4| = smoothAbs (Kink.zig (1 / 4 + 1 / 4)) at h1
    rw [sub_self, abs_zero] at h1
    exact (smoothAbs_pos _).ne h1
  · have h1 := ((RibbonCurl.mem_saturation_inftyRibbon_iff _).1 hm).2
    change smoothAbs (1 / 4 - 1 / 4) = |Kink.zig (1 / 4 + 1 / 4)| at h1
    have h2 := one_le_smoothAbs (1 / 4 - 1 / 4)
    rw [h1, hz] at h2
    norm_num [abs_of_pos] at h2

end Skein.RogerYang.PuncturedBall

end
