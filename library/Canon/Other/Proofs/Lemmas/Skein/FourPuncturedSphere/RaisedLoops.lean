import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.PairLoopSlide

/-!
# The loop around three of the four points

In the upper handlebody the loop around three of the points is raised past the arc in `y = -1`,
shrunk towards `(1, 1)` and lowered: it acts on the empty skein as the small loop around that point.

## Main results

* `Canon.PlatModel.markedAction_outerLoop_empty`
-/

noncomputable section

open Set Function Real MulOpposite
open scoped Manifold ContDiff Topology
open Canon.Skein.Closure (sn cn sn_add_one cn_add_one contDiff_sn contDiff_cn hasDerivAt_sn
  hasDerivAt_cn sn_sq_add_cn_sq exists_eq_add_int)
open Canon.Skein.FourPuncturedSphere (holeLoop outerLoop ellipsePoint contDiff_ellipsePoint
  periodic_ellipsePoint ellipsePoint_injective deriv_ellipsePoint_ne halfPlanePoint puncture)

namespace Canon.PlatModel

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The height profile along the circle: `1 / 32` where `y ≥ 1 / 2` and `3` where `y ≤ 0`. -/
def raisedHeight (t : ℝ) : ℝ :=
  1 / 32 + 95 / 32 * smoothTransition (1 - 2 * (-(1 / 2) + 6 / 5 * (cn t - sn t)))

/-- The centre of the circle shrunk by `l` towards `(1, 1)`. -/
def shrunkCentre (l : ℝ) : ℝ × ℝ := (1 - l / 2, 1 - 3 / 2 * l)

/-- A circle in the coordinates along and across the diagonal. -/
def tiltedCircle (O : ℝ × ℝ) (a : ℝ) : ℝ → ℝ × ℝ := ellipsePoint O (a, a) (a, -a)

lemma contDiff_raisedHeight : ContDiff ℝ ∞ raisedHeight :=
  contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul (contDiff_const.add (contDiff_const.mul
      (contDiff_cn.sub contDiff_sn)))))))

lemma tiltedCircle_apply (O : ℝ × ℝ) (a t : ℝ) :
    tiltedCircle O a t = (O.1 + a * (cn t + sn t), O.2 + a * (cn t - sn t)) := by
  refine Prod.ext ?_ ?_ <;> simp [tiltedCircle, ellipsePoint, cn, sn] <;> ring

lemma isRaisedLoop_tilted {O : ℝ × ℝ} {a : ℝ} (ha : 0 < a) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwp : Periodic w 1) (hm : ∀ t, raisedPoint (tiltedCircle O a t) (w t) ∈ upperHandlebody) :
    IsRaisedLoop (tiltedCircle O a) w :=
  ⟨contDiff_ellipsePoint _ _ _, hw, hm, periodic_ellipsePoint _ _ _, hwp,
    ellipsePoint_injective (by nlinarith), deriv_ellipsePoint_ne (by nlinarith)⟩

/-- The stages of raising, shrinking and lowering the circle. -/
lemma isRaisedLoop_shrunk {l u : ℝ} (hl : l ∈ Icc (1 / 10 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (h : l = 1 ∨ u = 1 ∨ l = 1 / 10) :
    IsRaisedLoop (tiltedCircle (shrunkCentre l) (l * (6 / 5)))
      fun t => 1 / 32 + u * (raisedHeight t - 1 / 32) := by
  have hl0 : (0 : ℝ) < l := by linarith [hl.1]
  have hper : Periodic raisedHeight 1 := fun t => by simp [raisedHeight, sn_add_one, cn_add_one]
  refine isRaisedLoop_tilted (by positivity)
    (contDiff_const.add (contDiff_const.mul (contDiff_raisedHeight.sub contDiff_const)))
    (fun t => by simp only [hper t]) fun t => ?_
  have hC := sn_sq_add_cn_sq t
  set P := 1 / 2 + 6 / 5 * (cn t + sn t) with hP
  set Q := -(1 / 2) + 6 / 5 * (cn t - sn t) with hQ
  have hPQ : (P - 1 / 2) ^ 2 + (Q + 1 / 2) ^ 2 = 72 / 25 := by
    rw [hP, hQ]; linear_combination (72 / 25 : ℝ) * hC
  have hH : raisedHeight t = 1 / 32 + 95 / 32 * smoothTransition (1 - 2 * Q) := rfl
  have hσ0 := smoothTransition.nonneg (1 - 2 * Q)
  rw [hH, tiltedCircle_apply]
  refine raisedPoint_mem (by nlinarith [hu.1]) ?_
  simp only [shrunkCentre]
  rw [show 1 - l / 2 + l * (6 / 5) * (cn t + sn t) = 1 + l * (P - 1) by rw [hP]; ring,
    show 1 - 3 / 2 * l + l * (6 / 5) * (cn t - sn t) = 1 + l * (Q - 1) by rw [hQ]; ring]
  intro hy
  rcases sq_eq_one_iff.1 hy with e | e
  · have hQ1 : Q = 1 := by
      have := (mul_eq_zero.1 (show l * (Q - 1) = 0 by linarith)).resolve_left hl0.ne'
      linarith
    rw [hQ1] at hPQ ⊢
    refine .inr (.inr ⟨?_, fun hx => ?_⟩)
    · rw [smoothTransition.zero_of_nonpos (by norm_num)]; norm_num
    rcases sq_eq_one_iff.1 hx with ex | ex
    · have : P = 1 := by
        have := (mul_eq_zero.1 (show l * (P - 1) = 0 by linarith)).resolve_left hl0.ne'
        linarith
      rw [this] at hPQ
      norm_num at hPQ
    · have hP1 : P ≤ -1 := by nlinarith [hl.2]
      nlinarith
  · rcases h with rfl | rfl | rfl
    · refine .inr (.inl ?_)
      have hQ1 : Q = -1 := by linarith
      rw [hQ1] at hPQ
      simp only [one_mul, add_sub_cancel]
      nlinarith
    · have hQ0 : Q ≤ 0 := by nlinarith [hl.2]
      refine .inl ?_
      rw [smoothTransition.one_of_one_le (by linarith)]
      norm_num
    · exfalso
      have hQ1 : Q = -19 := by linarith
      rw [hQ1] at hPQ
      nlinarith

/-- The mixed height across the diagonal of the loops between the outer loop and the circle. -/
def mixedAcross (s σ : ℝ) : ℝ :=
  (1 - s) * (7 / 2 * exp (4 * σ) - 3 / 2) + s * (1 + 12 / 5 * σ)

/-- The loops between the outer loop and the circle. -/
def mixedOuter (s t : ℝ) : ℝ × ℝ :=
  ((((1 - s) * 4 + s * (12 / 5)) * cn t + mixedAcross s (sn t)) / 2,
    (((1 - s) * 4 + s * (12 / 5)) * cn t - mixedAcross s (sn t)) / 2)

lemma contDiff_mixedOuter : ContDiff ℝ ∞ fun x : ℝ × ℝ => mixedOuter x.1 x.2 := by
  unfold mixedOuter mixedAcross sn cn
  fun_prop

lemma hasDerivAt_mixedAcross (s σ : ℝ) :
    HasDerivAt (mixedAcross s) ((1 - s) * (14 * exp (4 * σ)) + s * (12 / 5)) σ := by
  have h := ((((((hasDerivAt_id σ).const_mul 4).exp).const_mul (7 / 2 : ℝ)).sub_const
    (3 / 2)).const_mul (1 - s)).add
    ((((hasDerivAt_id σ).const_mul (12 / 5 : ℝ)).const_add 1).const_mul s)
  simp only [id_eq, mul_one] at h
  exact h.congr_deriv (by ring)

lemma mixedAcross_deriv_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (σ : ℝ) :
    0 < (1 - s) * (14 * exp (4 * σ)) + s * (12 / 5) := by
  rcases hs.1.eq_or_lt with e | e
  · rw [← e]; simp [exp_pos]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) (by positivity)) (by linarith)

lemma strictMono_mixedAcross {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : StrictMono (mixedAcross s) :=
  strictMono_of_deriv_pos fun σ => by
    rw [(hasDerivAt_mixedAcross s σ).deriv]; exact mixedAcross_deriv_pos hs σ

lemma isRaisedLoop_mixedOuter {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsRaisedLoop (mixedOuter s) fun _ => 1 / 32 := by
  set a := (1 - s) * 4 + s * (12 / 5) with ha
  have ha1 : 12 / 5 ≤ a ∧ a ≤ 4 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hmono := strictMono_mixedAcross hs
  refine ⟨contDiff_mixedOuter.comp (contDiff_const.prodMk contDiff_id), contDiff_const,
    fun t => raisedPoint_mem (by norm_num) fun hy => .inr (.inr ⟨by norm_num, fun hx => ?_⟩),
    fun t => by simp [mixedOuter, sn_add_one, cn_add_one], fun _ => rfl, fun u v e => ?_,
    fun t h => ?_⟩
  · have hC := sn_sq_add_cn_sq t
    set g := mixedAcross s (sn t) with hg
    simp only [mixedOuter, ← ha, ← hg] at hx hy
    have hpos : -(3 / 2) < g := by
      simp only [hg, mixedAcross]
      have hexp : -(3 / 2) < 7 / 2 * exp (4 * sn t) - 3 / 2 := by
        linarith [exp_pos (4 * sn t)]
      have hlin : -(3 / 2) < 1 + 12 / 5 * sn t := by nlinarith
      exact (convex_Ioi (-(3 / 2) : ℝ)) hexp hlin (sub_nonneg.2 hs.2) hs.1 (by ring)
    have htwo : (cn t = 0 ∧ g = 2) ∨ (2 / a) ^ 2 = cn t ^ 2 ∧ g = 0 := by
      rcases sq_eq_one_iff.1 hx with e₁ | e₁ <;> rcases sq_eq_one_iff.1 hy with e₂ | e₂
      · refine .inr ⟨?_, by linarith⟩
        rw [show 2 = a * cn t by linarith, mul_div_cancel_left₀ _ (by linarith)]
      · exact .inl ⟨(mul_eq_zero.1 (show a * cn t = 0 by linarith)).resolve_left (by linarith),
          by linarith⟩
      · linarith
      · refine .inr ⟨?_, by linarith⟩
        rw [show 2 = -(a * cn t) by linarith, neg_div, neg_sq,
          mul_div_cancel_left₀ _ (by linarith)]
    have hexp2 : 7 / 3 < exp 2 := lt_of_lt_of_le (by norm_num) (add_one_le_exp 2)
    rcases htwo with ⟨h0, h2⟩ | ⟨hc, h0⟩
    · rw [h0] at hC
      rcases sq_eq_one_iff.1 (show sn t ^ 2 = 1 by linarith) with e | e
      · rw [hg, e, mixedAcross] at h2
        have : 7 / 3 < exp (4 * 1) := hexp2.trans_le (exp_le_exp.2 (by norm_num))
        nlinarith [hs.1, hs.2]
      · rw [hg, mixedAcross] at h2
        have : exp (4 * sn t) < 1 := exp_lt_one_iff.2 (by linarith)
        exact h2.not_lt ((convex_Iio (2 : ℝ)) (show 7 / 2 * exp (4 * sn t) - 3 / 2 < 2 by linarith)
          (show 1 + 12 / 5 * sn t < 2 by linarith) (sub_nonneg.2 hs.2) hs.1 (by ring))
    · have hsn : 1 / 4 < sn t ^ 2 := by
        have hdiv : (2 / a) ^ 2 ≤ (5 / 6) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (by norm_num) (by linarith))
            ((div_le_iff₀ (by linarith)).2 (by linarith)) 2
        linarith
      rcases lt_or_ge (sn t) 0 with e | e
      · have := hmono.monotone (show sn t ≤ -(1 / 2) by nlinarith)
        rw [← hg, h0, mixedAcross] at this
        have hlt : exp (4 * -(1 / 2)) < 3 / 7 := by
          rw [show (4 : ℝ) * -(1 / 2) = -2 by norm_num, exp_neg,
            inv_lt_comm₀ (exp_pos _) (by norm_num)]
          linarith
        exact this.not_gt ((convex_Iio (0 : ℝ))
          (show 7 / 2 * exp (4 * -(1 / 2)) - 3 / 2 < 0 by linarith)
          (show (1 : ℝ) + 12 / 5 * -(1 / 2) < 0 by norm_num) (sub_nonneg.2 hs.2) hs.1 (by ring))
      · have := hmono.monotone e
        rw [← hg, h0, mixedAcross] at this
        norm_num at this
        nlinarith [hs.1, hs.2]
  · simp only [mixedOuter, Prod.mk.injEq, ← ha] at e
    exact exists_eq_add_int (hmono.injective (by linarith))
      (mul_left_cancel₀ (show a ≠ 0 by linarith) (by linarith))
  · have hg := (hasDerivAt_mixedAcross s (sn t)).comp t (hasDerivAt_sn t)
    have hc := (hasDerivAt_cn t).const_mul a
    have hd : HasDerivAt (mixedOuter s)
        ((a * -(2 * π * sn t) + ((1 - s) * (14 * exp (4 * sn t)) + s * (12 / 5)) *
            (2 * π * cn t)) / 2,
          (a * -(2 * π * sn t) - ((1 - s) * (14 * exp (4 * sn t)) + s * (12 / 5)) *
            (2 * π * cn t)) / 2) t :=
      ((hc.add hg).div_const 2).prodMk ((hc.sub hg).div_const 2)
    rw [hd.deriv, Prod.mk_eq_zero] at h
    have hC := sn_sq_add_cn_sq t
    have hsn : a * (2 * π * sn t) = 0 := by linarith
    have hcn : ((1 - s) * (14 * exp (4 * sn t)) + s * (12 / 5)) * (2 * π * cn t) = 0 := by linarith
    simp only [mul_eq_zero, (show a ≠ 0 by linarith), (mixedAcross_deriv_pos hs _).ne', pi_ne_zero,
      OfNat.ofNat_ne_zero, false_or] at hsn hcn
    rw [hsn, hcn] at hC
    norm_num at hC

lemma outerLoop_eq_mixedOuter (t : ℝ) : (outerLoop t : ℝ × ℝ) = mixedOuter 0 t := by
  show halfPlanePoint (ellipsePoint 0 (4, 0) (0, 4) t) = _
  simp [halfPlanePoint, ellipsePoint, mixedOuter, mixedAcross, sn, cn]
  constructor <;> ring_nf

lemma mixedOuter_one (t : ℝ) : mixedOuter 1 t = tiltedCircle (shrunkCentre 1) (1 * (6 / 5)) t := by
  rw [tiltedCircle_apply]
  simp [mixedOuter, mixedAcross, shrunkCentre]
  constructor <;> ring

/-- The small circles miss the four points. -/
private lemma small_circle_clear {v a P Q : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) (ha : 0 < a)
    (hlo : (1 - v) * (6 / 50) ≤ a) (hhi : a ≤ 6 / 50) (hPQ : P ^ 2 + Q ^ 2 = 2 * a ^ 2)
    (hx : (1 - (1 - v) / 10 / 2 + P) ^ 2 = 1) (hy : (1 - 3 / 2 * ((1 - v) / 10) + Q) ^ 2 = 1) :
    False := by
  have hle : a ^ 2 ≤ (6 / 50) ^ 2 := pow_le_pow_left₀ ha.le hhi 2
  rcases sq_eq_one_iff.1 hx with e | e
  · rcases sq_eq_one_iff.1 hy with e' | e'
    · rw [show P = (1 - v) / 20 by linarith, show Q = 3 * (1 - v) / 20 by linarith] at hPQ
      have hsq : ((1 - v) * (6 / 50)) ^ 2 ≤ a ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 h1) (by norm_num)) hlo 2
      linarith [sq_nonneg (1 - v), pow_pos ha 2]
    · have hQ : Q ≤ -1 := by linarith
      nlinarith only [hQ, hPQ, hle, sq_nonneg P]
  · have hP : P ≤ -1 := by linarith
    nlinarith only [hP, hPQ, hle, sq_nonneg Q]

/-- The small circles about `(1, 1)` between the shrunk circle and the loop of the puncture. -/
lemma isRaisedLoop_small {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    IsRaisedLoop (tiltedCircle (shrunkCentre ((1 - v) / 10))
      ((1 - v) * (6 / 50) + v * (√2 / 20))) fun _ => 1 / 32 := by
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, r = √2 / 20 ∧ 0 < r ∧ r ≤ 6 / 50 :=
    ⟨_, rfl, by positivity, by
      have : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      linarith⟩
  rw [← hr]
  have hlo : (1 - v) * (6 / 50) ≤ (1 - v) * (6 / 50) + v * r :=
    le_add_of_nonneg_right (mul_nonneg hv.1 hr'.1.le)
  have hhi : (1 - v) * (6 / 50) + v * r ≤ 6 / 50 := by
    linarith [mul_le_mul_of_nonneg_left hr'.2 hv.1]
  have ha : 0 < (1 - v) * (6 / 50) + v * r := by
    rcases hv.1.eq_or_lt with e | e
    · rw [← e]; norm_num
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hv.2) (by norm_num))
        (mul_pos e hr'.1)
  refine isRaisedLoop_tilted ha contDiff_const (fun _ => rfl) fun t => raisedPoint_mem
    (by norm_num) fun hy => .inr (.inr ⟨by norm_num, fun hx => ?_⟩)
  rw [tiltedCircle_apply] at hx hy
  refine small_circle_clear hv.1 hv.2 ha hlo hhi ?_ hx hy
  linear_combination (2 * ((1 - v) * (6 / 50) + v * r) ^ 2) * sn_sq_add_cn_sq t

/-- The last small circle is the loop of the puncture. -/
lemma skein_small_one :
    (isRaisedLoop_small (v := 1) (by simp)).skein R A =
      (isRaisedLoop_collar (holeLoop 2)).skein R A := by
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  rw [IsRaisedLoop.support_link, IsRaisedLoop.support_link]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : ∀ t, tiltedCircle (shrunkCentre ((1 - 1) / 10))
      ((1 - 1) * (6 / 50) + 1 * (√2 / 20)) t = (holeLoop 2 (1 / 8 - t) : ℝ × ℝ) := fun t => by
    show _ = ellipsePoint (puncture 2) (1 / 10, 0) (0, 1 / 10) (1 / 8 - t)
    rw [tiltedCircle_apply]
    simp only [ellipsePoint, shrunkCentre, puncture, sn, cn,
      show 2 * π * (1 / 8 - t) = π / 4 - 2 * π * t by ring, cos_sub, sin_sub, cos_pi_div_four,
      sin_pi_div_four, Matrix.cons_val, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    constructor <;> ring
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨t, rfl⟩
  · exact ⟨1 / 8 - t, by simp only [key]⟩
  · exact ⟨1 / 8 - t, by simp only [key, sub_sub_cancel]⟩

/-- **The outer loop.** The loop around three of the points acts on the empty skein as the loop
around `(1, 1)`. -/
theorem markedAction_outerLoop_empty :
    markedAction R A (op (outerLoop.skein Skein.FourPuncturedSphere.orientation R A))
        (handlebodyVacuum R A) =
      markedAction R A (op ((holeLoop 2).skein Skein.FourPuncturedSphere.orientation R A))
        (handlebodyVacuum R A) := by
  rw [markedAction_skein_empty, markedAction_skein_empty, ← skein_small_one]
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have l0 : (1 / 10 : ℝ) ∈ Icc (1 / 10 : ℝ) 1 := by norm_num
  have l1 : (1 : ℝ) ∈ Icc (1 / 10 : ℝ) 1 := by norm_num
  have hcirc : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun x : ℝ × ℝ => tiltedCircle (shrunkCentre (g x.1)) (g x.1 * (6 / 5)) x.2 :=
    fun hg => by
      unfold tiltedCircle ellipsePoint shrunkCentre
      fun_prop
  have hheight : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun x : ℝ × ℝ => 1 / 32 + g x.1 * (raisedHeight x.2 - 1 / 32) := fun hg =>
    contDiff_const.add ((hg.comp contDiff_fst).mul
      ((contDiff_raisedHeight.comp contDiff_snd).sub contDiff_const))
  calc (isRaisedLoop_collar outerLoop).skein R A
      = (isRaisedLoop_shrunk l1 i0 (.inl rfl)).skein R A :=
        IsRaisedLoop.skein_eq_of_family _ _ mixedOuter (fun _ _ => 1 / 32) contDiff_mixedOuter
          contDiff_const (fun s hs => isRaisedLoop_mixedOuter hs)
          (fun t => ⟨(outerLoop_eq_mixedOuter t).symm, rfl⟩)
          (fun t => ⟨mixedOuter_one t, by simp⟩)
    _ = (isRaisedLoop_shrunk l1 i1 (.inl rfl)).skein R A :=
        IsRaisedLoop.skein_eq_of_family _ _
          (fun _ => tiltedCircle (shrunkCentre 1) (1 * (6 / 5)))
          (fun u t => 1 / 32 + u * (raisedHeight t - 1 / 32))
          (hcirc contDiff_const) (hheight contDiff_id)
          (fun u hu => isRaisedLoop_shrunk l1 hu (.inl rfl))
          (fun t => ⟨rfl, rfl⟩) (fun t => ⟨rfl, rfl⟩)
    _ = (isRaisedLoop_shrunk l0 i1 (.inr (.inl rfl))).skein R A :=
        IsRaisedLoop.skein_eq_of_family _ _
          (fun s => tiltedCircle (shrunkCentre (1 - 9 / 10 * s)) ((1 - 9 / 10 * s) * (6 / 5)))
          (fun _ t => 1 / 32 + 1 * (raisedHeight t - 1 / 32))
          (hcirc (contDiff_const.sub (contDiff_const.mul contDiff_id)))
          (hheight contDiff_const)
          (fun s hs => isRaisedLoop_shrunk ⟨by linarith [hs.2], by linarith [hs.1]⟩ i1
            (.inr (.inl rfl)))
          (fun t => ⟨by norm_num, rfl⟩) (fun t => ⟨by norm_num, rfl⟩)
    _ = (isRaisedLoop_shrunk l0 i0 (.inr (.inr rfl))).skein R A :=
        IsRaisedLoop.skein_eq_of_family _ _
          (fun _ => tiltedCircle (shrunkCentre (1 / 10)) (1 / 10 * (6 / 5)))
          (fun u t => 1 / 32 + (1 - u) * (raisedHeight t - 1 / 32))
          (hcirc contDiff_const) (hheight (contDiff_const.sub contDiff_id))
          (fun u hu => isRaisedLoop_shrunk l0 ⟨by linarith [hu.2], by linarith [hu.1]⟩
            (.inr (.inr rfl)))
          (fun t => ⟨rfl, by simp⟩) (fun t => ⟨rfl, by simp⟩)
    _ = (isRaisedLoop_small (v := 1) i1).skein R A :=
        IsRaisedLoop.skein_eq_of_family _ _
          (fun v => tiltedCircle (shrunkCentre ((1 - v) / 10))
            ((1 - v) * (6 / 50) + v * (√2 / 20)))
          (fun _ _ => 1 / 32)
          (by unfold tiltedCircle ellipsePoint shrunkCentre; fun_prop) contDiff_const
          (fun v hv => isRaisedLoop_small hv)
          (fun t => ⟨by norm_num, by simp⟩) (fun t => ⟨rfl, rfl⟩)

end Canon.PlatModel

end
