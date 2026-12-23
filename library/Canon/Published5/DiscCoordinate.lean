import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Coordinates on the open unit ball

The open unit ball of `ℝ^n` is mapped to `ℝ^n` by stretching one coordinate after the other, from
the last to the first: a coordinate is compared with the length that the later ones leave to it. A
vector goes to infinity when it approaches the unit sphere, so that the map extends to the closed
ball with the value `∞` on the sphere.

These coordinates are used, and not a radial stretching, since they fit the suspension of unit
discs: when `v` is replaced by `(√(1 - s²) v, s)`, the new coordinate of the image depends on `s`
alone and the others stay.

## Main definitions

* `Published5.ballPoint v`: the image of a vector of the open unit ball.
* `Published5.discCoordinate v`: the same for all vectors, with the value `∞` outside the open ball.
-/

open Filter Metric Real Set
open scoped Topology

noncomputable section

namespace Published5

variable {n : ℕ}

/-- The greatest length that the coordinate `i` of a vector of the unit ball can have when the later
coordinates are given. -/
def restRadius (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  √(1 - ∑ j ∈ Finset.Ioi i, v j ^ 2)

/-- The image in `ℝ^n` of a vector of the open unit ball: the coordinate `v i` becomes `2 artanh t`,
where `t` is its quotient by the greatest length that it can have. -/
def ballPoint (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => 2 * artanh (v i / restRadius v i)

/-- In the open unit ball a coordinate does not reach its greatest length. -/
theorem abs_lt_restRadius {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < 1) (i : Fin n) :
    |v i| < restRadius v i := by
  rw [restRadius, lt_sqrt (abs_nonneg _), sq_abs]
  have h1 := Finset.add_sum_Ioi_eq_sum_Ici (f := fun j => v j ^ 2) i
  have h2 : ∑ j ∈ Finset.Ici i, v j ^ 2 ≤ ∑ j, v j ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
  have h3 : ∑ j, v j ^ 2 < 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_lt_one₀ (norm_nonneg v) hv two_ne_zero
  linarith

/-- The greatest length of a coordinate depends continuously on the vector. -/
theorem continuous_restRadius (i : Fin n) :
    Continuous fun v : EuclideanSpace ℝ (Fin n) => restRadius v i := by
  unfold restRadius
  fun_prop

theorem abs_div_restRadius_lt_one {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < 1) (i : Fin n) :
    |v i / restRadius v i| < 1 := by
  have h := abs_lt_restRadius hv i
  have h0 : 0 < restRadius v i := (abs_nonneg _).trans_lt h
  rwa [abs_div, abs_of_pos h0, div_lt_one h0]

/-- The inverse hyperbolic tangent is continuous on the open interval. -/
theorem continuousAt_artanh {t : ℝ} (ht : |t| < 1) : ContinuousAt artanh t := by
  rw [abs_lt] at ht
  have h : 0 < (1 + t) / (1 - t) := div_pos (by linarith) (by linarith)
  refine ContinuousAt.log (ContinuousAt.sqrt (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)) ?_
  · linarith
  · exact (sqrt_pos.2 h).ne'

theorem continuousAt_ballPoint {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < 1) :
    ContinuousAt ballPoint v := by
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
  have h0 : restRadius v i ≠ 0 := ((abs_nonneg _).trans_lt (abs_lt_restRadius hv i)).ne'
  have h1 : ContinuousAt (fun v : EuclideanSpace ℝ (Fin n) => v i / restRadius v i) v :=
    ContinuousAt.div (by fun_prop) (continuous_restRadius i).continuousAt h0
  exact ((continuousAt_artanh (abs_div_restRadius_lt_one hv i)).tendsto.comp h1).const_mul 2

/-- The inverse hyperbolic tangent is large near the ends of the interval. -/
theorem le_abs_artanh {t R : ℝ} (ht : |t| < 1) (h : tanh R ≤ |t|) : R ≤ |artanh t| := by
  rw [abs_lt] at ht
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at h
    have h1 := artanh_le_artanh (neg_one_lt_tanh R) ht.2 h
    rw [artanh_tanh] at h1
    exact h1.trans (le_abs_self _)
  · rw [abs_of_nonpos h0, le_neg, ← tanh_neg] at h
    have h1 := artanh_le_artanh ht.1 (tanh_lt_one (-R)) h
    rw [artanh_tanh, le_neg] at h1
    exact h1.trans (neg_le_abs _)

/-- A vector and its image point into the same half-spaces. -/
theorem mul_ballPoint_eq (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    v i * ballPoint v i = 2 * (|v i| * |artanh (v i / restRadius v i)|) := by
  have hq : 0 ≤ restRadius v i := sqrt_nonneg _
  have h : 0 ≤ v i * artanh (v i / restRadius v i) := by
    rcases le_total 0 (v i) with h | h
    · exact mul_nonneg h (artanh_nonneg (div_nonneg h hq))
    · exact mul_nonneg_of_nonpos_of_nonpos h (artanh_nonpos (div_nonpos_of_nonpos_of_nonneg h hq))
  rw [← abs_mul, abs_of_nonneg h, ballPoint]
  ring

/-- The inner product of a vector with its image tends to infinity towards the unit sphere. -/
theorem tendsto_inner_ballPoint {v₀ : EuclideanSpace ℝ (Fin n)} (hv₀ : ‖v₀‖ = 1) :
    Tendsto (fun v : EuclideanSpace ℝ (Fin n) => inner ℝ (ballPoint v) v) (𝓝[ball 0 1] v₀)
      atTop := by
  -- the first coordinate that is not zero has its greatest length
  obtain ⟨i, hi, hmin⟩ : ∃ i, v₀ i ≠ 0 ∧ ∀ j < i, v₀ j = 0 := by
    have h : ∃ i, v₀ i ≠ 0 := by
      by_contra! h
      exact zero_ne_one ((norm_eq_zero.2 (PiLp.ext h)).symm.trans hv₀)
    obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n)) {i | v₀ i ≠ 0} h
    exact ⟨i, hi, fun j hj => by_contra fun hj0 => hmin j hj0 hj⟩
  have hrest : restRadius v₀ i = |v₀ i| := by
    have h1 := Finset.add_sum_Ioi_eq_sum_Ici (f := fun j => v₀ j ^ 2) i
    have h2 : ∑ j ∈ Finset.Ici i, v₀ j ^ 2 = ∑ j, v₀ j ^ 2 :=
      Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
        rw [hmin j (by simpa using hj), zero_pow two_ne_zero]
    rw [← EuclideanSpace.real_norm_sq_eq, hv₀] at h2
    rw [restRadius, ← sqrt_sq_eq_abs]
    congr 1
    linarith
  have ha : 0 < |v₀ i| := abs_pos.2 hi
  refine tendsto_atTop.2 fun R => ?_
  have h1 : ∀ᶠ v : EuclideanSpace ℝ (Fin n) in 𝓝 v₀, |v₀ i| / 2 < |v i| :=
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin n) => |v i|).continuousAt.eventually
      (lt_mem_nhds (half_lt_self ha))
  have h2 : ∀ᶠ v : EuclideanSpace ℝ (Fin n) in 𝓝 v₀,
      tanh (|R| / |v₀ i|) < |v i / restRadius v i| := by
    have h : ContinuousAt (fun v : EuclideanSpace ℝ (Fin n) => |v i / restRadius v i|) v₀ :=
      (ContinuousAt.div (by fun_prop) (continuous_restRadius i).continuousAt
        (hrest ▸ ha.ne')).abs
    refine h.eventually (lt_mem_nhds ?_)
    dsimp only
    rw [hrest, abs_div, abs_abs, div_self ha.ne']
    exact tanh_lt_one _
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with v hv h1 h2
  calc R ≤ |R| := le_abs_self R
    _ = 2 * (|v₀ i| / 2 * (|R| / |v₀ i|)) := by field_simp
    _ ≤ 2 * (|v i| * |artanh (v i / restRadius v i)|) := by
      gcongr
      exact le_abs_artanh (abs_div_restRadius_lt_one (mem_ball_zero_iff.1 hv) i) h2.le
    _ = v i * ballPoint v i := (mul_ballPoint_eq v i).symm
    _ ≤ ∑ i, v i * ballPoint v i :=
      Finset.single_le_sum (f := fun i => v i * ballPoint v i) (fun j _ => by
        rw [mul_ballPoint_eq]; positivity) (Finset.mem_univ i)
    _ = inner ℝ (ballPoint v) v := by simp [PiLp.inner_apply]

/-- The image of a vector in the one-point compactification of `ℝ^n`: inside the open unit ball that
of `ballPoint`, and `∞` elsewhere. -/
def discCoordinate (v : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n)) :=
  open scoped Classical in if ‖v‖ < 1 then ballPoint v else .infty

/-- Near the unit sphere the inner product of a vector with its finite image is large. -/
theorem eventually_lt_inner_discCoordinate {v₀ : EuclideanSpace ℝ (Fin n)}
    (h : discCoordinate v₀ = .infty) (h₀ : ‖v₀‖ ≤ 1) (R : ℝ) :
    ∀ᶠ v in 𝓝 v₀, ∀ u : EuclideanSpace ℝ (Fin n), discCoordinate v = u → R < inner ℝ u v := by
  have h₁ : ‖v₀‖ = 1 :=
    h₀.antisymm (not_lt.1 fun h' => OnePoint.coe_ne_infty _ ((if_pos h').symm.trans h))
  filter_upwards [eventually_nhdsWithin_iff.1
    ((tendsto_inner_ballPoint h₁).eventually (eventually_gt_atTop R))] with v hv u hu
  by_cases hv1 : ‖v‖ < 1
  · rw [← OnePoint.coe_injective ((if_pos hv1).symm.trans hu)]
    exact hv (mem_ball_zero_iff.2 hv1)
  · exact (OnePoint.infty_ne_coe u ((if_neg hv1).symm.trans hu)).elim

/-- The coordinates are continuous on the sphere as well. -/
theorem continuous_discCoordinate :
    Continuous (discCoordinate : EuclideanSpace ℝ (Fin n) → _) := by
  refine continuous_iff_continuousAt.2 fun v₀ => ?_
  rcases lt_trichotomy ‖v₀‖ 1 with h | h | h
  · have hev : ∀ᶠ v : EuclideanSpace ℝ (Fin n) in 𝓝 v₀, ‖v‖ < 1 :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds h)
    exact (OnePoint.continuous_coe.continuousAt.comp (continuousAt_ballPoint h)).congr
      (hev.mono fun v hv => (if_pos hv).symm)
  · rw [ContinuousAt, discCoordinate, if_neg h.not_lt,
      OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    obtain ⟨R, hR⟩ := hs.isBounded.exists_norm_le
    filter_upwards [eventually_lt_inner_discCoordinate (if_neg h.not_lt) h.le R] with v hv
    by_cases hv1 : ‖v‖ < 1
    · refine .inl ⟨ballPoint v, fun hvs => ?_, (if_pos hv1).symm⟩
      exact (hv _ (if_pos hv1)).not_ge ((real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hv1.le).trans (hR _ hvs)))
    · exact .inr (if_neg hv1)
  · have hev : ∀ᶠ v : EuclideanSpace ℝ (Fin n) in 𝓝 v₀, 1 < ‖v‖ :=
      continuous_norm.continuousAt.eventually (lt_mem_nhds h)
    exact continuousAt_const.congr (hev.mono fun v hv => (if_neg hv.not_gt).symm)

end Published5
