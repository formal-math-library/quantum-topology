import Canon.Sutured.Models.BallBands

/-!
# A product neighbourhood of a meridian disc of the ball

The vertical disc `q₀ = 0` of the ball with one suture, thickened so that over its rim the two
edges of the annulus are preserved: the point `(a, b)` of the disc moves at time `s` to the point
`(k, a √(1 - 2k²b²), b √(1 + 2k²a²)) / √(1 + k²)`, where `k` runs over `(-1/4, 1/4)`.

## Main definitions

* `Sutured.Test.meridianMap`: the product neighbourhood.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold

noncomputable section

namespace Sutured.Test

/-- The width of the thickening at time `s`. -/
def meridianWidth (s : ℝ) : ℝ := bandHeight s / 4

theorem sq_meridianWidth_lt (s : ℝ) : meridianWidth s ^ 2 < 1 / 16 := by
  have h : bandHeight s ^ 2 < 1 := by
    rw [sq_bandHeight, div_lt_one (by positivity)]; linarith
  rw [meridianWidth, div_pow]; linarith

theorem contDiff_meridianWidth : ContDiff ℝ ∞ meridianWidth := by
  unfold meridianWidth bandHeight
  exact ((contDiff_id.div (((contDiff_const (c := (1 : ℝ))).add (contDiff_id.pow 2)).sqrt
    fun x => (show (0 : ℝ) < 1 + id x ^ 2 by positivity).ne')
    fun x => Real.sqrt_ne_zero'.2 (show (0 : ℝ) < 1 + id x ^ 2 by positivity))).div_const _

/-- The time at which the width is `k`. -/
def meridianTime (k : ℝ) : ℝ := 4 * k / Real.sqrt (1 - (4 * k) ^ 2)

theorem meridianTime_meridianWidth (s : ℝ) : meridianTime (meridianWidth s) = s := by
  have hp : (0 : ℝ) < 1 + s ^ 2 := by positivity
  rw [meridianTime, meridianWidth, mul_div_cancel₀ _ (four_ne_zero : (4 : ℝ) ≠ 0), sq_bandHeight,
    one_sub_div hp.ne', add_sub_cancel_right, one_div, Real.sqrt_inv, bandHeight, div_inv_eq_mul,
    div_mul_cancel₀ _ (Real.sqrt_pos.2 hp).ne']

theorem meridianWidth_meridianTime {k : ℝ} (hk : k ^ 2 < 1 / 16) :
    meridianWidth (meridianTime k) = k := by
  have hp : 0 < 1 - (4 * k) ^ 2 := by nlinarith
  have e : Real.sqrt (1 + meridianTime k ^ 2) = (Real.sqrt (1 - (4 * k) ^ 2))⁻¹ := by
    rw [meridianTime, div_pow, Real.sq_sqrt hp.le, ← Real.sqrt_inv]
    congr 1
    rw [eq_comm, inv_eq_iff_eq_inv, one_add_div hp.ne', sub_add_cancel, inv_div, div_one]
  have hs := (Real.sqrt_pos.2 hp).ne'
  rw [meridianWidth, bandHeight, e, meridianTime, div_inv_eq_mul, div_mul_cancel₀ _ hs]
  ring

theorem contDiffAt_meridianTime {k : ℝ} (hk : k ^ 2 < 1 / 16) :
    ContDiffAt ℝ ∞ meridianTime k := by
  have hp : 0 < 1 - (4 * k) ^ 2 := by nlinarith
  exact (contDiffAt_const.mul contDiffAt_id).div
    ((contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_id).pow 2)).sqrt hp.ne')
    (Real.sqrt_pos.2 hp).ne'

/-- The motion of the disc at width `k`, which keeps the distance from the centre. -/
def bend (p : EuclideanSpace ℝ (Fin 2)) (k : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0 * Real.sqrt (1 - 2 * k ^ 2 * p 1 ^ 2), p 1 * Real.sqrt (1 + 2 * k ^ 2 * p 0 ^ 2)]

/-- The auxiliary divisor of the inverse motion. -/
def unbendDiv (y : EuclideanSpace ℝ (Fin 2)) (k : ℝ) : ℝ :=
  1 + 2 * k ^ 2 * (y 0 ^ 2 + y 1 ^ 2) +
    Real.sqrt ((1 + 2 * k ^ 2 * (y 0 ^ 2 + y 1 ^ 2)) ^ 2 - 8 * k ^ 2 * y 1 ^ 2)

/-- The second coordinate of the inverse motion. -/
def unbendSecond (y : EuclideanSpace ℝ (Fin 2)) (k : ℝ) : ℝ :=
  y 1 * Real.sqrt (2 / unbendDiv y k)

/-- The inverse motion. -/
def unbend (y : EuclideanSpace ℝ (Fin 2)) (k : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[y 0 / Real.sqrt (1 - 2 * k ^ 2 * unbendSecond y k ^ 2), unbendSecond y k]

theorem sum_sq_le_one_of_norm_le {p : EuclideanSpace ℝ (Fin 2)} (h : ‖p‖ ≤ 1) :
    p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
  have e := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) p
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at e
  rw [← e]; exact pow_le_one₀ (norm_nonneg _) h

theorem norm_le_one_of_sum_sq {p : EuclideanSpace ℝ (Fin 2)} (h : p 0 ^ 2 + p 1 ^ 2 ≤ 1) :
    ‖p‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_two]
  simpa [sq_abs] using h

theorem bend_radicand_pos {p : EuclideanSpace ℝ (Fin 2)} {k : ℝ} (hp : ‖p‖ ≤ 1)
    (hk : k ^ 2 < 1 / 16) : 0 < 1 - 2 * k ^ 2 * p 1 ^ 2 := by
  have := sum_sq_le_one_of_norm_le hp
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg k]

theorem sum_sq_bend {p : EuclideanSpace ℝ (Fin 2)} {k : ℝ} (hp : ‖p‖ ≤ 1) (hk : k ^ 2 < 1 / 16) :
    bend p k 0 ^ 2 + bend p k 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  have h1 := bend_radicand_pos hp hk
  simp [bend, mul_pow, Real.sq_sqrt h1.le,
    Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 2 * k ^ 2 * p 0 ^ 2 by positivity)]
  ring

theorem norm_bend_le {p : EuclideanSpace ℝ (Fin 2)} {k : ℝ} (hp : ‖p‖ ≤ 1) (hk : k ^ 2 < 1 / 16) :
    ‖bend p k‖ ≤ 1 :=
  norm_le_one_of_sum_sq ((sum_sq_bend hp hk).trans_le (sum_sq_le_one_of_norm_le hp))

theorem unbendDiv_bend {p : EuclideanSpace ℝ (Fin 2)} {k : ℝ} (hp : ‖p‖ ≤ 1)
    (hk : k ^ 2 < 1 / 16) : unbendDiv (bend p k) k = 2 * (1 + 2 * k ^ 2 * p 0 ^ 2) := by
  have h1 := bend_radicand_pos hp hk
  have h2 : bend p k 1 ^ 2 = p 1 ^ 2 * (1 + 2 * k ^ 2 * p 0 ^ 2) := by
    simp [bend, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 2 * k ^ 2 * p 0 ^ 2 by positivity)]
  have h3 : 0 ≤ 1 + 2 * k ^ 2 * (p 0 ^ 2 - p 1 ^ 2) := by
    nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg (p 0))]
  rw [unbendDiv, sum_sq_bend hp hk, h2,
    show (1 + 2 * k ^ 2 * (p 0 ^ 2 + p 1 ^ 2)) ^ 2 -
      8 * k ^ 2 * (p 1 ^ 2 * (1 + 2 * k ^ 2 * p 0 ^ 2)) =
        (1 + 2 * k ^ 2 * (p 0 ^ 2 - p 1 ^ 2)) ^ 2 by ring, Real.sqrt_sq h3]
  ring

theorem unbend_bend {p : EuclideanSpace ℝ (Fin 2)} {k : ℝ} (hp : ‖p‖ ≤ 1) (hk : k ^ 2 < 1 / 16) :
    unbend (bend p k) k = p := by
  have h1 := bend_radicand_pos hp hk
  have h2 : (0 : ℝ) < 1 + 2 * k ^ 2 * p 0 ^ 2 := by positivity
  have hb : unbendSecond (bend p k) k = p 1 := by
    rw [unbendSecond, unbendDiv_bend hp hk, ← div_div, div_self two_ne_zero, one_div,
      Real.sqrt_inv]
    simp [bend, (Real.sqrt_pos.2 h2).ne']
  have h3 := (Real.sqrt_pos.2 h1).ne'
  ext i
  fin_cases i
  · simp [unbend, hb]
    simp [bend, h3]
  · simp [unbend, hb]

/-- The radicand of the divisor is positive on the disc. -/
theorem unbend_radicand_pos {y : EuclideanSpace ℝ (Fin 2)} {k : ℝ} (hy : ‖y‖ ≤ 1)
    (hk : k ^ 2 < 1 / 16) :
    0 < (1 + 2 * k ^ 2 * (y 0 ^ 2 + y 1 ^ 2)) ^ 2 - 8 * k ^ 2 * y 1 ^ 2 := by
  have h := sum_sq_le_one_of_norm_le hy
  nlinarith [sq_nonneg (y 0), sq_nonneg k, mul_nonneg (sq_nonneg k) (sq_nonneg (y 0)),
    mul_nonneg (sq_nonneg k) (sub_nonneg.2 h)]

theorem two_le_unbendDiv {y : EuclideanSpace ℝ (Fin 2)} {k : ℝ} (hy : ‖y‖ ≤ 1)
    (hk : k ^ 2 < 1 / 16) : 2 ≤ unbendDiv y k := by
  have h := sum_sq_le_one_of_norm_le hy
  have h0 : 0 ≤ 1 - 2 * k ^ 2 * (y 0 ^ 2 + y 1 ^ 2) := by
    nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.2 h)]
  have h1 : 1 - 2 * k ^ 2 * (y 0 ^ 2 + y 1 ^ 2) ≤
      Real.sqrt ((1 + 2 * k ^ 2 * (y 0 ^ 2 + y 1 ^ 2)) ^ 2 - 8 * k ^ 2 * y 1 ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg (y 0))])
  rw [unbendDiv]; linarith

theorem sq_unbendSecond {y : EuclideanSpace ℝ (Fin 2)} {k : ℝ} (hy : ‖y‖ ≤ 1)
    (hk : k ^ 2 < 1 / 16) : unbendSecond y k ^ 2 = y 1 ^ 2 * 2 / unbendDiv y k := by
  rw [unbendSecond, mul_pow, Real.sq_sqrt (div_nonneg zero_le_two
    (zero_le_two.trans (two_le_unbendDiv hy hk))), ← mul_div_assoc]

theorem unbend_radicand_second_pos {y : EuclideanSpace ℝ (Fin 2)} {k : ℝ} (hy : ‖y‖ ≤ 1)
    (hk : k ^ 2 < 1 / 16) : 0 < 1 - 2 * k ^ 2 * unbendSecond y k ^ 2 := by
  have hw := two_le_unbendDiv hy hk
  have h1 : unbendSecond y k ^ 2 ≤ y 1 ^ 2 := by
    rw [sq_unbendSecond hy hk, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)
  have h2 := sum_sq_le_one_of_norm_le hy
  nlinarith [sq_nonneg (y 0), sq_nonneg k]

theorem bend_unbend {y : EuclideanSpace ℝ (Fin 2)} {k : ℝ} (hy : ‖y‖ ≤ 1) (hk : k ^ 2 < 1 / 16) :
    bend (unbend y k) k = y := by
  have hw0 : 0 < unbendDiv y k := by linarith [two_le_unbendDiv hy hk]
  have hrad := unbend_radicand_second_pos hy hk
  have hs := (Real.sqrt_pos.2 hrad).ne'
  set u := unbendSecond y k with hu
  -- the quadratic equation of the second coordinate
  have hquad : u ^ 2 * (1 + 2 * k ^ 2 * (y 0 ^ 2 + y 1 ^ 2)) - 2 * k ^ 2 * (u ^ 2) ^ 2 = y 1 ^ 2 := by
    have hD := Real.sq_sqrt (unbend_radicand_pos hy hk).le
    have hu2 := sq_unbendSecond hy hk
    rw [← hu] at hu2
    have hw := hw0.ne'
    rw [hu2]
    field_simp
    rw [unbendDiv] at hw ⊢
    linear_combination -(y 1 ^ 2) * hD
  have ha : (unbend y k) 0 ^ 2 = y 0 ^ 2 / (1 - 2 * k ^ 2 * u ^ 2) := by
    simp [unbend, div_pow, ← hu, Real.sq_sqrt hrad.le]
  have h0 : bend (unbend y k) k 0 = y 0 := by
    simp [bend, unbend, ← hu]
    field_simp
  have h1 : bend (unbend y k) k 1 = y 1 := by
    have hv : bend (unbend y k) k 1 = u * Real.sqrt (1 + 2 * k ^ 2 * (unbend y k) 0 ^ 2) := by
      simp [bend, unbend, ← hu]
    have hw' : 0 < Real.sqrt (2 / unbendDiv y k) := Real.sqrt_pos.2 (by positivity)
    have hsq : bend (unbend y k) k 1 ^ 2 = y 1 ^ 2 := by
      rw [hv, mul_pow, Real.sq_sqrt (by positivity), ha, mul_div_assoc', one_add_div hrad.ne',
        mul_div_assoc', div_eq_iff hrad.ne']
      linear_combination hquad
    have hpos : 0 ≤ bend (unbend y k) k 1 * y 1 := by
      rw [hv, hu, unbendSecond,
        show ∀ a b c : ℝ, a * b * c * a = a ^ 2 * b * c from fun a b c => by ring]
      positivity
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h
    · rw [h] at hpos
      have : y 1 = 0 := sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg (y 1)))
      rw [h, this, neg_zero]
  ext i
  fin_cases i
  exacts [h0, h1]

theorem norm_unbend_le {y : EuclideanSpace ℝ (Fin 2)} {k : ℝ} (hy : ‖y‖ ≤ 1)
    (hk : k ^ 2 < 1 / 16) : ‖unbend y k‖ ≤ 1 := by
  refine norm_le_one_of_sum_sq (le_trans (le_of_eq ?_) (sum_sq_le_one_of_norm_le hy))
  have h1 := unbend_radicand_second_pos hy hk
  have e : bend (unbend y k) k = y := bend_unbend hy hk
  conv_rhs => rw [← e]
  have h2 : 0 ≤ 1 - 2 * k ^ 2 * (unbend y k) 1 ^ 2 := by simpa [unbend] using h1.le
  have h3 : bend (unbend y k) k 0 = (unbend y k) 0 *
      Real.sqrt (1 - 2 * k ^ 2 * (unbend y k) 1 ^ 2) := by simp [bend]
  have h4 : bend (unbend y k) k 1 = (unbend y k) 1 *
      Real.sqrt (1 + 2 * k ^ 2 * (unbend y k) 0 ^ 2) := by simp [bend]
  rw [h3, h4, mul_pow, mul_pow, Real.sq_sqrt h2, Real.sq_sqrt (by positivity)]
  ring

/-- The cyclic exchange of the axes that carries the vertical axis to the first. -/
def axisCycle : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)

theorem axisCycle_apply (u : EuclideanSpace ℝ (Fin 3)) :
    axisCycle u = !₂[u 2, u 0, u 1] := by
  ext i
  fin_cases i <;> simp [axisCycle, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'] <;> rfl

/-- The product neighbourhood of the meridian disc. -/
def meridianMap (p : ClosedBall 2 × ℝ) : ClosedBall 3 :=
  ClosedBall.mk (axisCycle (slicePoint (bend p.1.val (meridianWidth p.2), meridianWidth p.2)))
    ((LinearIsometryEquiv.norm_map _ _).trans_le
      (norm_slicePoint_le (norm_bend_le p.1.norm_val_le (sq_meridianWidth_lt _))))

/-- The left inverse of the neighbourhood, in space. -/
def meridianBack (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (unbend (sliceBack (axisCycle.symm u)).1 (sliceBack (axisCycle.symm u)).2,
    meridianTime (sliceBack (axisCycle.symm u)).2)

theorem meridianBack_meridianMap (p : ClosedBall 2 × ℝ) :
    meridianBack (meridianMap p).val = (p.1.val, p.2) := by
  simp [meridianBack, meridianMap, sliceBack_slicePoint,
    unbend_bend p.1.norm_val_le (sq_meridianWidth_lt _), meridianTime_meridianWidth]

theorem contMDiff_meridianMap : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ meridianMap := by
  refine ClosedBall.contMDiff_mk ?_ _
  intro p
  have hk := sq_meridianWidth_lt p.2
  have h1 := bend_radicand_pos p.1.norm_val_le hk
  have hW : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ => meridianWidth q.2)
      (p.1.val, p.2) := contDiff_meridianWidth.contDiffAt.comp _ contDiffAt_snd
  have hc : ∀ i, ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ => q.1 i) (p.1.val, p.2) :=
    fun i => ((EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffAt).comp _ contDiffAt_fst
  have hb : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝ => bend q.1 (meridianWidth q.2)) (p.1.val, p.2) := by
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    · simpa [bend] using (hc 0).mul ((contDiffAt_const.sub ((contDiffAt_const.mul (hW.pow 2)).mul
        ((hc 1).pow 2))).sqrt h1.ne')
    · simpa [bend] using (hc 1).mul ((contDiffAt_const.add ((contDiffAt_const.mul (hW.pow 2)).mul
        ((hc 0).pow 2))).sqrt (show (0 : ℝ) < 1 + 2 * meridianWidth p.2 ^ 2 * p.1.val 0 ^ 2 by
          positivity).ne')
  exact ContDiffAt.comp_contMDiffAt (f := fun q : ClosedBall 2 × ℝ => (q.1.val, q.2)) (x := p)
    (axisCycle.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
      (contDiff_slicePoint.contDiffAt.comp _ (hb.prodMk hW))) (contMDiff_prodVal p)

/-- The open set onto which the neighbourhood maps. -/
def meridianRange : Set (ClosedBall 3) :=
  {q | (axisCycle.symm q.val) 2 ^ 2 < 1 ∧ (sliceBack (axisCycle.symm q.val)).2 ^ 2 < 1 / 16}

theorem isOpen_meridianRange : IsOpen meridianRange := by
  have hc : Continuous fun q : ClosedBall 3 => axisCycle.symm q.val :=
    axisCycle.symm.continuous.comp ClosedBall.continuous_val
  have hU : IsOpen {u : EuclideanSpace ℝ (Fin 3) | u 2 ^ 2 < 1} :=
    isOpen_lt (((EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous).pow 2) continuous_const
  have hs : ContinuousOn (fun u => (sliceBack u).2 ^ 2) {u | u 2 ^ 2 < 1} := fun u hu =>
    ((continuous_snd.continuousAt.comp (contDiffAt_sliceBack hu).continuousAt).pow
      2).continuousWithinAt
  exact (hs.isOpen_inter_preimage hU isOpen_Iio).preimage hc

theorem meridianMap_mem_meridianRange (p : ClosedBall 2 × ℝ) :
    meridianMap p ∈ meridianRange := by
  simp only [meridianRange, mem_ofPred_eq, meridianMap, ClosedBall.val_mk,
    LinearIsometryEquiv.symm_apply_apply, sliceBack_slicePoint]
  exact ⟨sq_slicePoint_two_lt _, sq_meridianWidth_lt _⟩

theorem continuousAt_meridianBack {q : ClosedBall 3} (hq : q ∈ meridianRange) :
    ContDiffAt ℝ ∞ meridianBack q.val := by
  obtain ⟨h, hk⟩ := hq
  set v := axisCycle.symm q.val
  have hy : ‖(sliceBack v).1‖ ≤ 1 :=
    norm_sliceBack_le h ((LinearIsometryEquiv.norm_map _ _).trans_le q.norm_val_le)
  have hS : ContDiffAt ℝ ∞ (fun u => sliceBack (axisCycle.symm u)) q.val :=
    ContDiffAt.comp (f := fun u => axisCycle.symm u) (g := sliceBack) q.val (contDiffAt_sliceBack h)
      axisCycle.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  set z := sliceBack v
  have hc : ∀ i, ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) × ℝ => w.1 i) z := fun i =>
    ((EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffAt).comp _ contDiffAt_fst
  have hW : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) × ℝ => w.2) z := contDiffAt_snd
  have hP : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) × ℝ =>
      1 + 2 * w.2 ^ 2 * (w.1 0 ^ 2 + w.1 1 ^ 2)) z :=
    contDiffAt_const.add ((contDiffAt_const.mul (hW.pow 2)).mul (((hc 0).pow 2).add ((hc 1).pow 2)))
  have hD : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) × ℝ => unbendDiv w.1 w.2) z :=
    hP.add (((hP.pow 2).sub ((contDiffAt_const.mul (hW.pow 2)).mul ((hc 1).pow 2))).sqrt
      (unbend_radicand_pos hy hk).ne')
  have hw0 : 0 < unbendDiv z.1 z.2 := by linarith [two_le_unbendDiv hy hk]
  have hu : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) × ℝ => unbendSecond w.1 w.2) z :=
    (hc 1).mul ((contDiffAt_const.div hD hw0.ne').sqrt
      (show (0 : ℝ) < 2 / unbendDiv z.1 z.2 by positivity).ne')
  have hrad := unbend_radicand_second_pos hy hk
  have hub : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) × ℝ => unbend w.1 w.2) z := by
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact ((hc 0).div ((contDiffAt_const.sub ((contDiffAt_const.mul
        (hW.pow 2)).mul (hu.pow 2))).sqrt hrad.ne') (Real.sqrt_pos.2 hrad).ne').congr_of_eventuallyEq
          (.of_forall fun w => by simp [unbend])
    · simpa [unbend] using hu
  exact ContDiffAt.comp (f := fun u => sliceBack (axisCycle.symm u))
    (g := fun w : EuclideanSpace ℝ (Fin 2) × ℝ => (unbend w.1 w.2, meridianTime w.2)) q.val
    (hub.prodMk ((contDiffAt_meridianTime hk).comp z hW)) hS

theorem isOpenEmbedding_meridianMap : Topology.IsOpenEmbedding meridianMap := by
  have hy : ∀ q : meridianRange, ‖(sliceBack (axisCycle.symm q.1.val)).1‖ ≤ 1 := fun q =>
    norm_sliceBack_le q.2.1 ((LinearIsometryEquiv.norm_map _ _).trans_le q.1.norm_val_le)
  have hback : Continuous fun q : meridianRange => meridianBack q.1.val :=
    continuous_iff_continuousAt.2 fun q =>
      (continuousAt_meridianBack q.2).continuousAt.comp (f := fun q : meridianRange => q.1.val)
        (ClosedBall.continuous_val.comp continuous_subtype_val).continuousAt
  let e : ClosedBall 2 × ℝ ≃ₜ meridianRange :=
    { toFun := fun p => ⟨meridianMap p, meridianMap_mem_meridianRange p⟩
      invFun := fun q => (ClosedBall.mk (meridianBack q.1.val).1 (norm_unbend_le (hy q) q.2.2),
        (meridianBack q.1.val).2)
      left_inv := fun p => by
        refine Prod.ext (ClosedBall.ext ?_) ?_ <;> simp [meridianBack_meridianMap]
      right_inv := fun q => by
        refine Subtype.ext (ClosedBall.ext ?_)
        simp [meridianMap, meridianBack, meridianWidth_meridianTime q.2.2,
          bend_unbend (hy q) q.2.2, slicePoint_sliceBack q.2.1]
      continuous_toFun := contMDiff_meridianMap.continuous.subtype_mk _
      continuous_invFun := ((continuous_fst.comp hback).subtype_mk _).prodMk
        (continuous_snd.comp hback) }
  exact isOpen_meridianRange.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

theorem bijective_mfderiv_meridianMap (p : ClosedBall 2 × ℝ) :
    Function.Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) meridianMap p) := by
  set g : ClosedBall 3 → EuclideanSpace ℝ (Fin 2) × ℝ := fun q => meridianBack q.val
  have hg : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) g (meridianMap p) :=
    ((continuousAt_meridianBack (meridianMap_mem_meridianRange p)).comp_contMDiffAt
      (ClosedBall.contMDiff_val (meridianMap p))).mdifferentiableAt (by simp)
  have hgs : g ∘ meridianMap = fun q : ClosedBall 2 × ℝ => (q.1.val, q.2) :=
    funext meridianBack_meridianMap
  set L := mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) meridianMap p
  have hs : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) meridianMap p :=
    (contMDiff_meridianMap p).mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun q => (g q).1)
      (meridianMap p) :=
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).differentiableAt).comp_mdifferentiableAt hg
  have h2 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => (g q).2) (meridianMap p) :=
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).differentiableAt).comp_mdifferentiableAt hg
  have hfst : (fun q => (g q).1) ∘ meridianMap = (ClosedBall.val : ClosedBall 2 → _) ∘ Prod.fst :=
    funext fun q => congrArg Prod.fst (congrFun hgs q)
  have hsnd : (fun q => (g q).2) ∘ meridianMap = Prod.snd :=
    funext fun q => congrArg Prod.snd (congrFun hgs q)
  have e1 := mfderiv_comp p h1 hs
  have e2 := mfderiv_comp p h2 hs
  rw [hfst, mfderiv_comp p ((ClosedBall.contMDiff_val p.1).mdifferentiableAt (by simp))
    mdifferentiableAt_fst, mfderiv_fst] at e1
  rw [hsnd, mfderiv_snd] at e2
  have hinj : Function.Injective L := by
    intro a a' h
    refine Prod.ext ((ClosedBall.bijective_mvfderiv_val p.1).1 ?_) ?_
    · exact (congrArg (fun T => T a) e1).trans ((congrArg
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun q => (g q).1) (meridianMap p)) h).trans
        (congrArg (fun T => T a') e1).symm)
    · exact (congrArg (fun T => T a) e2).trans ((congrArg
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => (g q).2) (meridianMap p)) h).trans
        (congrArg (fun T => T a') e2).symm)
  refine ⟨hinj, ?_⟩
  let L' : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := L.toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L') (by simp)).1 hinj

theorem norm_meridianMap_eq_one_iff (p : ClosedBall 2 × ℝ) :
    ‖(meridianMap p).val‖ = 1 ↔ ‖p.1.val‖ = 1 := by
  let y : ClosedBall 2 := ClosedBall.mk (bend p.1.val (meridianWidth p.2))
    (norm_bend_le p.1.norm_val_le (sq_meridianWidth_lt _))
  have e : ‖(meridianMap p).val‖ = ‖(slice (y, meridianWidth p.2)).val‖ :=
    LinearIsometryEquiv.norm_map _ _
  have e2 : ‖y.val‖ = ‖p.1.val‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    exact congrArg Real.sqrt (sum_sq_bend p.1.norm_val_le (sq_meridianWidth_lt _))
  rw [e, norm_slice_eq_one_iff]
  show ‖y.val‖ = 1 ↔ _
  rw [e2]

theorem meridianMap_mem_boundary_iff (p : ClosedBall 2 × ℝ) :
    meridianMap p ∈ (𝓡∂ 3).boundary (ClosedBall 3) ↔ p.1 ∈ (𝓡∂ 2).boundary (ClosedBall 2) := by
  rw [ClosedBall.boundary_eq, ClosedBall.boundary_eq]
  exact norm_meridianMap_eq_one_iff p

theorem val_meridianMap_two (p : ClosedBall 2 × ℝ) :
    (meridianMap p).val 2 = p.1.val 1 *
      Real.sqrt (1 + 2 * meridianWidth p.2 ^ 2 * p.1.val 0 ^ 2) /
        Real.sqrt (1 + meridianWidth p.2 ^ 2) := by
  simp [meridianMap, axisCycle_apply, slicePoint, bend]
  ring

/-- Over the rim the two edges are kept: the height is beyond one exactly when the disc's is. -/
theorem meridianMap_height_iff {x : ClosedBall 2} (hx : ‖x.val‖ = 1) (t : ℝ) :
    ((Real.sqrt 2)⁻¹ ≤ (meridianMap (x, t)).val 2 ↔ (Real.sqrt 2)⁻¹ ≤ x.val 1) ∧
      ((meridianMap (x, t)).val 2 ≤ -(Real.sqrt 2)⁻¹ ↔ x.val 1 ≤ -(Real.sqrt 2)⁻¹) ∧
      (|(meridianMap (x, t)).val 2| ≤ (Real.sqrt 2)⁻¹ ↔ |x.val 1| ≤ (Real.sqrt 2)⁻¹) := by
  set k := meridianWidth t
  have hk : k ^ 2 < 1 / 16 := sq_meridianWidth_lt t
  have hx2 : x.val 0 ^ 2 + x.val 1 ^ 2 = 1 := by
    have e := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) x.val
    simpa [hx, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using e.symm
  have hc : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set b := x.val 1
  set F := Real.sqrt (1 + 2 * k ^ 2 * x.val 0 ^ 2) / Real.sqrt (1 + k ^ 2)
  have hF : 0 < F := by positivity
  have hz : (meridianMap (x, t)).val 2 = b * F := by
    rw [val_meridianMap_two, mul_div_assoc]
  have hd : (b * F) ^ 2 - 1 / 2 = (b ^ 2 - 1 / 2) * ((1 - 2 * k ^ 2 * (b ^ 2 - 1 / 2)) / (1 + k ^ 2)) := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      show x.val 0 ^ 2 = 1 - b ^ 2 by linarith]
    field_simp
    ring
  have hG : 0 < (1 - 2 * k ^ 2 * (b ^ 2 - 1 / 2)) / (1 + k ^ 2) := by
    refine div_pos ?_ (by positivity)
    nlinarith [sq_nonneg (x.val 0), sq_nonneg b]
  have hsq : ((b * F) ^ 2 ≤ 1 / 2 ↔ b ^ 2 ≤ 1 / 2) ∧ (1 / 2 ≤ (b * F) ^ 2 ↔ 1 / 2 ≤ b ^ 2) := by
    constructor <;> constructor <;> intro <;> nlinarith
  have habs : ∀ a : ℝ, |a| ≤ (Real.sqrt 2)⁻¹ ↔ a ^ 2 ≤ 1 / 2 := fun a => by
    rw [← hc, sq_le_sq, abs_of_pos (show (0 : ℝ) < (Real.sqrt 2)⁻¹ by positivity)]
  have hpos : ∀ a : ℝ, (Real.sqrt 2)⁻¹ ≤ a ↔ 0 ≤ a ∧ 1 / 2 ≤ a ^ 2 := fun a => by
    rw [← hc]
    exact ⟨fun h => ⟨le_trans (by positivity) h, pow_le_pow_left₀ (by positivity) h 2⟩,
      fun h => le_of_pow_le_pow_left₀ two_ne_zero h.1 h.2⟩
  have hneg : ∀ a : ℝ, a ≤ -(Real.sqrt 2)⁻¹ ↔ a ≤ 0 ∧ 1 / 2 ≤ a ^ 2 := fun a => by
    rw [le_neg, hpos, neg_nonneg, neg_sq]
  rw [hz, hpos, hpos, hneg, hneg, habs, habs, hsq.1, hsq.2]
  refine ⟨and_congr_left' ?_, and_congr_left' ?_, Iff.rfl⟩
  · exact mul_nonneg_iff_of_pos_right hF
  · constructor <;> intro <;> nlinarith

theorem meridianMap_zero (x : ClosedBall 2) :
    (meridianMap (x, 0)).val = !₂[0, x.val 0, x.val 1] := by
  simp [meridianMap, axisCycle_apply, slicePoint, bend, meridianWidth, bandHeight]

theorem meridianMap_image_zero :
    meridianMap '' {p | p.2 = 0} = {q : ClosedBall 3 | q.val 0 = 0} := by
  ext q
  constructor
  · rintro ⟨⟨x, t⟩, (rfl : t = 0), rfl⟩
    show (meridianMap (x, 0)).val 0 = 0
    simp [meridianMap_zero]
  · intro (hq : q.val 0 = 0)
    have hn : ‖(!₂[q.val 1, q.val 2] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
      refine norm_le_one_of_sum_sq ?_
      have h := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) q.val
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hq] at h
      have := pow_le_one₀ (n := 2) (norm_nonneg _) q.norm_val_le
      simp; linarith
    refine ⟨(ClosedBall.mk _ hn, 0), rfl, ClosedBall.ext ?_⟩
    rw [meridianMap_zero]
    ext i
    fin_cases i <;> simp [hq]

/-- The vertical arc of the band over the point `w` of the circle. -/
def meridianArc (w : Circle) : Set (ClosedBall 3) :=
  range fun t : unitInterval => band (w, 2 * (t : ℝ) - 1)

theorem isEmbedding_meridianArc (w : Circle) :
    Topology.IsEmbedding fun t : unitInterval => band (w, 2 * (t : ℝ) - 1) :=
  (band_isEmbedding.comp (isEmbedding_prodMkRight w)).comp
    ((((Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).trans (Homeomorph.addRight (-1))).isEmbedding).comp
      Topology.IsEmbedding.subtypeVal)

theorem band_mem_meridianArc_iff {w z : Circle} {s : ℝ} :
    band (z, s) ∈ meridianArc w ↔ z = w ∧ s ∈ Icc (-1 : ℝ) 1 := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨rfl, rfl⟩ : w = z ∧ 2 * (t : ℝ) - 1 = s := by simpa using band_injective ht
    exact ⟨rfl, by linarith [t.2.1], by linarith [t.2.2]⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨(s + 1) / 2, by linarith [h.1], by linarith [h.2]⟩, by ring_nf⟩

/-- The meridian disc meets the band in vertical arcs over the two points of the circle with real
part zero; each is a component. -/
theorem connectedComponentIn_meridian {y : ClosedBall 3}
    (hy : y ∈ {q : ClosedBall 3 | q.val 0 = 0} ∩ band '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) :
    ∃ w : Circle, (w : ℂ).re = 0 ∧ connectedComponentIn
      ({q : ClosedBall 3 | q.val 0 = 0} ∩ band '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) y = meridianArc w := by
  obtain ⟨hy0, ⟨z, t⟩, ht, rfl⟩ := hy
  have hre : ∀ (z' : Circle) (t' : ℝ), (band (z', t')).val 0 = 0 ↔ (z' : ℂ).re = 0 := fun z' t' => by
    have : (Real.sqrt (1 + t' ^ 2))⁻¹ ≠ 0 := by positivity
    simp [band, bandPoint, this]
  have hz : (z : ℂ).re = 0 := (hre z t).1 hy0
  refine ⟨z, hz, ?_⟩
  set Y := {q : ClosedBall 3 | q.val 0 = 0} ∩ band '' {p | p.2 ∈ Icc (-1 : ℝ) 1}
  have hmem : band (z, t) ∈ meridianArc z := band_mem_meridianArc_iff.2 ⟨rfl, ht⟩
  have hsub : meridianArc z ⊆ Y := by
    rintro - ⟨s, rfl⟩
    exact ⟨(hre _ _).2 hz, _, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, rfl⟩
  refine subset_antisymm (fun q hq => ?_)
    ((isPreconnected_range (isEmbedding_meridianArc z).continuous).subset_connectedComponentIn
      hmem hsub)
  obtain ⟨hq0, ⟨z', t'⟩, ht', rfl⟩ := connectedComponentIn_subset _ _ hq
  refine band_mem_meridianArc_iff.2 ⟨?_, ht'⟩
  have hz' := (hre z' t').1 hq0
  by_contra hne
  have hc : Continuous fun q : ClosedBall 3 => q.val 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      ClosedBall.continuous_val
  have him : ∀ (w : Circle), (w : ℂ).re = 0 → (w : ℂ).im ^ 2 = 1 := fun w h => by
    have e := Complex.sq_norm_sub_sq_re (w : ℂ)
    rw [Circle.norm_coe, h] at e; linarith
  have h1 : ∀ (w : Circle) (s : ℝ),
      (band (w, s)).val 1 = (Real.sqrt (1 + s ^ 2))⁻¹ * (w : ℂ).im := fun w s => by
    simp [band, bandPoint]
  have hopp : (z' : ℂ).im = -(z : ℂ).im := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((him z' hz').trans (him z hz).symm) with h | h
    · exact absurd (Circle.ext (Complex.ext (hz'.trans hz.symm) h)) hne
    · exact h
  have key : ∃ r ∈ connectedComponentIn Y (band (z, t)), r.val 1 = 0 := by
    have hC := isPreconnected_connectedComponentIn (F := Y) (x := band (z, t))
    have hy' := mem_connectedComponentIn (hsub hmem)
    have a : 0 < (Real.sqrt (1 + t ^ 2))⁻¹ := by positivity
    have a' : 0 < (Real.sqrt (1 + t' ^ 2))⁻¹ := by positivity
    rcases le_total 0 (z : ℂ).im with h | h
    · obtain ⟨r, hr, e⟩ := hC.intermediate_value hq hy' hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from
        ⟨by rw [h1, hopp]; nlinarith, by rw [h1]; positivity⟩)
      exact ⟨r, hr, e⟩
    · obtain ⟨r, hr, e⟩ := hC.intermediate_value hy' hq hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from
        ⟨by rw [h1]; nlinarith, by rw [h1, hopp]; nlinarith⟩)
      exact ⟨r, hr, e⟩
  obtain ⟨r, hr, hr1⟩ := key
  obtain ⟨hr0, ⟨w, s⟩, -, rfl⟩ := connectedComponentIn_subset _ _ hr
  have hw := him w ((hre w s).1 hr0)
  have hs : (Real.sqrt (1 + s ^ 2))⁻¹ ≠ 0 := by positivity
  rw [h1, mul_eq_zero] at hr1
  rw [hr1.resolve_left hs] at hw
  norm_num at hw

/-- Off the set of the points over `w`, the bottom of the band is joined to the top. -/
theorem bottom_mem_connectedComponentIn {C : Set (ClosedBall 3)} {w : Circle}
    (h : ∀ s ∈ Icc (-1 : ℝ) 1, band (w, s) ∉ C) :
    band (w, -1) ∈ connectedComponentIn (band '' {p | p.2 ∈ Icc (-1 : ℝ) 1} \ C) (band (w, 1)) := by
  refine (isPreconnected_Icc.image (fun s : ℝ => band (w, s))
    (band_isEmbedding.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem _ ⟨by norm_num, le_rfl⟩) ?_
      (mem_image_of_mem _ ⟨le_rfl, by norm_num⟩)
  rintro - ⟨s, hs, rfl⟩
  exact ⟨⟨(w, s), hs, rfl⟩, h s hs⟩

end Sutured.Test
