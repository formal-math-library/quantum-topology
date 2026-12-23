import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.ThinPlaced
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.ThinRates

/-!
# Thin straightening at the top index

Above the rows all vectors of the plane are negative, so the height of a saddle is strictly
concave.  Its tilt fades and its form goes straight to that of the model of the top index, and one
rate of the window keeps the points of every stage in the window over the ball and their horizontal
coordinates in the gaps.  So every stage is thin, placed and centred.

## Main definitions

* `TangleGeneral.Higher.SaddleGraph.topForm`, `topPath`: the model and the path to it.
* `TangleGeneral.Higher.SaddleGraph.IsTopRate`: the rates of the window.

## Main results

* `TangleGeneral.Higher.SaddleGraph.rest_staged_topPath_upTo_five`: the end of the path.
* `TangleGeneral.Higher.SaddleGraph.isOpen_setOf_isTopRate`, `exists_isTopRate`.
* `TangleGeneral.Higher.SaddleGraph.isThin_staged_top`: **every stage is thin.**
* `TangleGeneral.Higher.SaddleGraph.isThin_topModel`: the model at the origin.
* `TangleGeneral.Higher.SaddleGraph.IsThin.isPlacedIn_top`, `isCentredFamily_top`: placed and
  centred.
-/

open Set Filter Function Metric HigherBord
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

namespace SaddleGraph

variable {k n j l m : ℕ} (Γ : SaddleGraph k n j l) (hj : n < j)

include hj in
/-- **Above the rows no vector has vanishing rows.** -/
theorem eq_zero_of_mem_others_top {s : ExtSimplex l} {z : Fin (n + 1) → ℝ}
    (hz : z ∈ Γ.others s) : z = 0 := by
  refine Γ.injective_frame s ((funext fun i ↦ ?_).trans (map_zero _).symm)
  induction i using Fin.lastCases with
  | last => simpa using Γ.frame_last s z
  | cast r => exact hz r (by rw [morseWeight_top (not_le.2 hj)]; norm_num)

include hj in
/-- So the Hessians are negative on all of the plane. -/
theorem hessian_neg_top (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) {z : Fin (n + 1) → ℝ}
    (hz : z ≠ 0) : Γ.hessian s v z z < 0 :=
  Γ.hessian_neg s v z hz fun y hy ↦ by
    rw [Γ.eq_zero_of_mem_others_top hj hy, map_zero]

include hj in
/-- **The height is negative off the centre.** -/
theorem height_neg_top (s : ExtSimplex l) {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    Γ.height s v < 0 := by
  simpa [Γ.height_zero, Γ.fderiv_height_zero] using
    Γ.height_lt_add_fderiv s 0 v fun u ↦ Γ.hessian_neg_top hj s u hv

include hj in
/-- It falls along the rays from the centre. -/
theorem height_le_height_smul_top (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t ≤ 1) : Γ.height s v ≤ Γ.height s (t • v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases ht₁.eq_or_lt with rfl | ht₁
  · simp
  have h₁ := Γ.height_lt_add_fderiv s (t • v) (-t • v)
    fun u ↦ Γ.hessian_neg_top hj s u (smul_ne_zero (neg_ne_zero.2 ht₀.ne') hv)
  have h₂ := Γ.height_lt_add_fderiv s (t • v) ((1 - t) • v)
    fun u ↦ Γ.hessian_neg_top hj s u (smul_ne_zero (sub_ne_zero.2 ht₁.ne') hv)
  rw [← add_smul, add_neg_cancel, zero_smul, Γ.height_zero, map_smul, smul_eq_mul] at h₁
  rw [← add_smul, add_sub_cancel, one_smul, map_smul, smul_eq_mul] at h₂
  have hlow := Γ.height_neg_top hj s (smul_ne_zero ht₀.ne' hv)
  nlinarith [mul_pos ht₀ (sub_pos.2 ht₁)]

/-- **The form of the model of the top index**: eight times the horizontal square, negated. -/
def topForm (s : ExtSimplex l) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
  (-8 : ℝ) • ∑ r : Fin (k + n),
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) r.castSucc).comp
      (Γ.frame s)).smulRight
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) r.castSucc).comp
      (Γ.frame s))

/-- Its values. -/
theorem topForm_apply (s : ExtSimplex l) (a b : Fin (n + 1) → ℝ) :
    Γ.topForm s a b =
      -8 * ∑ r : Fin (k + n), Γ.frame s a r.castSucc * Γ.frame s b r.castSucc := by
  simp [topForm]

/-- It is negative. -/
theorem topForm_neg (s : ExtSimplex l) {z : Fin (n + 1) → ℝ} (hz : z ≠ 0) :
    Γ.topForm s z z < 0 := by
  obtain ⟨r, hr⟩ : ∃ r : Fin (k + n), Γ.frame s z r.castSucc ≠ 0 := by
    by_contra! h
    refine hz (Γ.injective_frame s ((funext fun i ↦ ?_).trans (map_zero _).symm))
    induction i using Fin.lastCases with
    | last => simpa using Γ.frame_last s z
    | cast r => exact h r
  rw [topForm_apply]
  nlinarith [mul_self_pos.2 hr, Finset.single_le_sum
    (f := fun r : Fin (k + n) ↦ Γ.frame s z r.castSucc * Γ.frame s z r.castSucc)
    (fun r _ ↦ mul_self_nonneg _) (Finset.mem_univ r)]

/-- It moves smoothly. -/
theorem contDiff_topForm : ContDiff ℝ ∞ fun y ↦ Γ.topForm (toSimplex y) := by
  refine contDiff_clm_apply_iff.2 fun a ↦ contDiff_clm_apply_iff.2 fun b ↦ ?_
  simp only [topForm_apply]
  exact contDiff_const.mul (ContDiff.sum fun r _ ↦
    (contDiff_pi.1 (Γ.contDiff_frame.clm_apply contDiff_const) _).mul
      (contDiff_pi.1 (Γ.contDiff_frame.clm_apply contDiff_const) _))

/-- **The path to the model of the top index.** -/
def topPath : Γ.StraightPath where
  tilt u s := (1 - Real.smoothTransition u) • Γ.restSlope 0 s
  form u s := (1 - Real.smoothTransition u) • Γ.hessian s 0 + Real.smoothTransition u • Γ.topForm s
  contDiff_tilt := (contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
    (Γ.contDiff_restSlope_zero.comp contDiff_snd)
  contDiff_form := ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
    (Γ.contDiff_hessian_zero.comp contDiff_snd)).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        (Γ.contDiff_topForm.comp contDiff_snd))
  leftInverse_tilt u s z := by simp [Γ.leftInverse_restSlope]
  tilt_last u s z := by simp [Γ.restSlope_last, Γ.fderiv_height_zero]
  form_symm u s a b := by simp [topForm_apply, Γ.hessian_symm s 0 a b, mul_comm]
  form_pos _ _ _ hz hmem := absurd (Γ.eq_zero_of_mem_others_top hj hmem) hz
  form_neg u s z hz _ := (convex_Iio (0 : ℝ)) (Γ.hessian_neg_top hj s 0 hz) (Γ.topForm_neg s hz)
    (sub_nonneg.2 (Real.smoothTransition.le_one u)) (Real.smoothTransition.nonneg u) (by ring)
  tilt_zero s := by simp
  form_zero s := by simp
  end_other h := absurd h (not_le.2 hj)
  end_fold h := absurd h (not_le.2 hj)

/-- The path commutes with maps of vertices. -/
theorem topPath_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (Γ.spatial f).topPath hj = (Γ.topPath hj).spatial f :=
  rfl

/-- **At the end it is the model over the plane.** -/
theorem rest_staged_topPath_upTo_five (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    (Γ.staged (Γ.topPath hj) (Progress.upTo l 5)).rest v s =
      (∑ r, morseWeight k n j r * Γ.frame s v r.castSucc ^ 2) • lastUnit k n := by
  rw [rest_staged_upTo_five]
  simp [topPath, topForm_apply, morseWeight_top (not_le.2 hj), sq, ← mul_assoc]
  norm_num [Finset.mul_sum, mul_assoc]

variable (P : Γ.StraightPath) {K : Fin (k + (n + 1)) → ℕ} (ρ : ExtSimplex l → ℝ)
  (I : ∀ i, IntSimplex (K i) l)

/-- The points of the frozen stages at least as high as a bound are over the ball with their
horizontal offsets below a gap. -/
def IsTopWindow (s : ExtSimplex l) (X c : ℝ) : Prop :=
  ∀ (w : stagePairs) (v : Fin (n + 1) → ℝ), -c ≤ (Γ.stageSaddle P w).height s v →
    ‖v‖ < ρ s ∧ ∀ r : Fin (k + n),
      |Γ.frame s v r.castSucc + (Γ.stageSaddle P w).rest v s r.castSucc| < X

/-- **The rates of the window at the top**: the window is small against the room and holds only
such points. -/
def IsTopRate (s : ExtSimplex l) (β : ℝ) : Prop :=
  β ∈ Ioo (0 : ℝ) 1 ∧
    β * saddleReach (d := k + n) I s < 3 * saddleRoom (d := k + n) I Γ.centre s ^ 2 ∧
    Γ.IsTopWindow P ρ s (saddleRoom (d := k + n) I Γ.centre s)
      (β * saddleReach (d := k + n) I s)

variable {Γ P ρ I} {s : ExtSimplex l} {β β' : ℝ}

/-- **With a rate of the window the smaller ones are allowed.** -/
theorem IsTopRate.mono (h : Γ.IsTopRate P ρ I s β) (h₀ : 0 < β') (hle : β' ≤ β) :
    Γ.IsTopRate P ρ I s β' := by
  have hm := mul_le_mul_of_nonneg_right hle (saddleReach_pos (d := k + n) (I := I) s).le
  exact ⟨⟨h₀, hle.trans_lt h.1.2⟩, hm.trans_lt h.2.1,
    fun w v hv ↦ h.2.2 w v ((neg_le_neg hm).trans hv)⟩

/-- The allowed rates of the window form an interval. -/
theorem ordConnected_setOf_isTopRate : OrdConnected {β | Γ.IsTopRate P ρ I s β} :=
  ⟨fun _ hx _ hy _ hz ↦ IsTopRate.mono hy (hx.1.1.trans_le hz.1) hz.2⟩

/-- The rates pull back. -/
theorem isTopRate_spatial_iff (f : Fin (m + 1) → Fin (l + 1)) (t : ExtSimplex m) (β : ℝ) :
    (Γ.spatial f).IsTopRate (P.spatial f) (ρ ∘ ExtSimplex.map f) (fun i ↦ (I i).spatial f) t β ↔
      Γ.IsTopRate P ρ I (ExtSimplex.map f t) β :=
  Iff.rfl

variable (P) in
/-- The displacements of the frozen stages move continuously. -/
theorem continuous_rest_stageSaddle :
    Continuous fun x : (ExtSimplex l × stagePairs) × (Fin (n + 1) → ℝ) ↦
      (Γ.stageSaddle P x.1.2).rest x.2 x.1.1 := by
  let X := (ExtSimplex l × stagePairs) × (Fin (n + 1) → ℝ)
  have hs : Continuous fun x : X ↦ x.1.1 := continuous_fst.comp continuous_fst
  have hw : Continuous fun x : X ↦ x.1.2.1 :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hrest : Continuous fun x : X ↦ Γ.rest x.2 x.1.1 :=
    (Γ.contDiff_rest.continuous.comp (continuous_snd.prodMk (continuous_subtype_val.comp hs))
      ).congr fun x ↦ by simp only [Function.comp_apply]; rw [toSimplex_val x.1.1]
  have htilt : Continuous fun x : X ↦ P.tilt x.1.2.1.2 x.1.1 :=
    (P.contDiff_tilt.continuous.comp
      ((continuous_snd.comp hw).prodMk (continuous_subtype_val.comp hs))).congr fun x ↦ by
        simp only [Function.comp_apply]; rw [toSimplex_val x.1.1]
  have hform : Continuous fun x : X ↦ P.form x.1.2.1.2 x.1.1 :=
    (P.contDiff_form.continuous.comp
      ((continuous_snd.comp hw).prodMk (continuous_subtype_val.comp hs))).congr fun x ↦ by
        simp only [Function.comp_apply]; rw [toSimplex_val x.1.1]
  show Continuous fun x : X ↦ Γ.stagedRest P (Progress.frozen l x.1.2) x.2 x.1.1
  simp only [stagedRest, Progress.frozen, Fin.val_zero, if_true]
  exact ((continuous_const.sub (continuous_fst.comp hw)).smul hrest).add
    ((continuous_fst.comp hw).smul ((htilt.clm_apply continuous_snd).add
      ((continuous_const.mul ((hform.clm_apply continuous_snd).clm_apply continuous_snd)).smul
        continuous_const)))

include hj

variable (P) in
/-- **The windows with only points over the ball in the gap form an open set.** -/
theorem isOpen_setOf_isTopWindow (hρ : Continuous ρ) :
    IsOpen {x : ExtSimplex l × ℝ × ℝ | Γ.IsTopWindow P ρ x.1 x.2.1 x.2.2} := by
  refine isOpen_iff_mem_nhds.2 fun x₀ hx₀ ↦ ?_
  let M := |ρ x₀.1| + 1
  let Y := (ExtSimplex l × ℝ × ℝ) × (stagePairs × (Fin (n + 1) → ℝ))
  have hrest : Continuous fun x : Y ↦ (Γ.stageSaddle P x.2.1).rest x.2.2 x.1.1 :=
    (continuous_rest_stageSaddle P).comp
      (((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))
  let A : Set Y := {x | (Γ.stageSaddle P x.2.1).height x.1.1 x.2.2 < -x.1.2.2}
  let B : Set Y := {x | ‖x.2.2‖ < ρ x.1.1 ∧ ∀ r : Fin (k + n),
    |Γ.frame x.1.1 x.2.2 r.castSucc + (Γ.stageSaddle P x.2.1).rest x.2.2 x.1.1 r.castSucc| <
      x.1.2.1}
  have hlow : IsOpen A :=
    isOpen_lt ((continuous_apply _).comp hrest)
      (continuous_snd.comp (continuous_snd.comp continuous_fst)).neg
  have hgood : IsOpen B := by
    simp only [B, ofPred_and, ofPred_forall]
    exact (isOpen_lt (continuous_snd.comp continuous_snd).norm
      (hρ.comp (continuous_fst.comp continuous_fst))).inter (isOpen_iInter_of_finite fun r ↦
        isOpen_lt (((continuous_apply _).comp ((Γ.continuous_frame.comp
          (continuous_fst.comp continuous_fst)).clm_apply (continuous_snd.comp continuous_snd))
            ).add ((continuous_apply _).comp hrest)).abs
              (continuous_fst.comp (continuous_snd.comp continuous_fst)))
  have hball := ((isCompact_univ (X := stagePairs)).prod
    (isCompact_closedBall (0 : Fin (n + 1) → ℝ) M)).eventually_forall_of_forall_eventually
    (x₀ := x₀) (P := fun x y ↦ (x, y) ∈ A ∪ B) fun y _ ↦ (hlow.union hgood).mem_nhds
      ((lt_or_ge ((Γ.stageSaddle P y.1).height x₀.1 y.2) (-x₀.2.2)).imp id
        fun h ↦ hx₀ y.1 y.2 h)
  have hsphere := ((isCompact_univ (X := stagePairs)).prod
    (isCompact_sphere (0 : Fin (n + 1) → ℝ) M)).eventually_forall_of_forall_eventually
    (x₀ := x₀) (P := fun x y ↦ (x, y) ∈ A) fun y hy ↦ hlow.mem_nhds (lt_of_not_ge fun h ↦ by
      have := (hx₀ y.1 y.2 h).1
      rw [mem_sphere_zero_iff_norm.1 hy.2] at this
      linarith [le_abs_self (ρ x₀.1), show M = |ρ x₀.1| + 1 from rfl])
  filter_upwards [hball, hsphere] with x hb hs w v hv
  have hM : 0 < M := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  rcases le_or_gt ‖v‖ M with hle | hgt
  · exact (hb (w, v) ⟨trivial, mem_closedBall_zero_iff.2 hle⟩).resolve_left hv.not_gt
  · have hn := hM.trans hgt
    refine absurd (hv.trans ((Γ.stageSaddle P w).height_le_height_smul_top hj x.1 v
      (div_pos hM hn) ((div_le_one hn).2 hgt.le))) (not_le.2 (hs (w, _) ⟨trivial, ?_⟩))
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (div_pos hM hn).le,
      div_mul_cancel₀ _ hn.ne']

section Rates

variable (hρ : Continuous ρ)
include hρ

/-- **The rates form an open set.** -/
theorem isOpen_setOf_isTopRate :
    IsOpen {q : ExtSimplex l × ℝ | Γ.IsTopRate P ρ I q.1 q.2} := by
  have hL := (continuous_saddleReach (d := k + n) (I := I)).comp
    (continuous_fst : Continuous (Prod.fst : ExtSimplex l × ℝ → _))
  have hg := (continuous_saddleRoom (d := k + n) (I := I) Γ.continuous_centre).comp
    (continuous_fst : Continuous (Prod.fst : ExtSimplex l × ℝ → _))
  simp only [IsTopRate, ofPred_and]
  exact (isOpen_Ioo.preimage continuous_snd).inter
    ((isOpen_lt (continuous_snd.mul hL) (continuous_const.mul (hg.pow 2))).inter
      ((isOpen_setOf_isTopWindow hj P hρ).preimage
        (continuous_fst.prodMk (hg.prodMk (continuous_snd.mul hL)))))

variable (P) in
/-- **Each parameter has a rate.** -/
theorem exists_isTopRate (hρ₀ : 0 < ρ s)
    (hc : ∀ i a, ¬ ((I i).a a s ≤ Γ.centre s i ∧ Γ.centre s i ≤ (I i).b a s)) :
    ∃ β, Γ.IsTopRate P ρ I s β := by
  have hX : 0 < saddleRoom (d := k + n) I Γ.centre s := saddleRoom_pos hc
  have h0 : Γ.IsTopWindow P ρ s (saddleRoom (d := k + n) I Γ.centre s) 0 := fun w v hv ↦ by
    obtain rfl : v = 0 := by_contra fun hne ↦
      ((Γ.stageSaddle P w).height_neg_top hj s hne).not_ge (neg_zero.symm.le.trans hv)
    exact ⟨by simpa using hρ₀, fun r ↦ by simpa [(Γ.stageSaddle P w).rest_zero] using hX⟩
  have hwin : ∀ᶠ β : ℝ in 𝓝[>] 0, Γ.IsTopWindow P ρ s (saddleRoom (d := k + n) I Γ.centre s)
      (β * saddleReach (d := k + n) I s) :=
    ((Continuous.continuousAt (f := fun β : ℝ ↦ (s, saddleRoom (d := k + n) I Γ.centre s,
      β * saddleReach (d := k + n) I s)) (x := (0 : ℝ)) (by fun_prop)).eventually
        ((isOpen_setOf_isTopWindow hj P hρ).mem_nhds (by simpa using h0))).filter_mono
          nhdsWithin_le_nhds
  have hsmall : ∀ᶠ β : ℝ in 𝓝[>] 0, β * saddleReach (d := k + n) I s <
      3 * saddleRoom (d := k + n) I Γ.centre s ^ 2 :=
    ((continuous_id.mul continuous_const).continuousAt.eventually (gt_mem_nhds
      (by simpa using pow_pos hX 2))).filter_mono nhdsWithin_le_nhds
  obtain ⟨β, ⟨h₁, h₂⟩, h₃⟩ := ((hwin.and hsmall).and (Ioo_mem_nhdsGT one_pos)).exists
  exact ⟨β, h₃, h₂, h₁⟩

end Rates

section Stages

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {J : ∀ i, IntSimplex (K i) l} (hσ : IsCentredFamily (d := k + n) σ Γ.centre)
  (R : SqueezeRates l) (ξ : Progress l)

omit hj in
/-- Squeezed in the last coordinate the intervals are small about the centre. -/
theorem isThinBox_squeezedTimes_top (s : ExtSimplex l) :
    IsThinBox (d := k + n) (squeezedTimes (d := k + n) σ.I 0 Γ.centre hσ.smooth R) 0 (Γ.centre s) s
      (R.rows s * saddleReach (d := k + n) σ.I s) (saddleRoom (d := k + n) σ.I Γ.centre s)
      (R.rows s * saddleRoom (d := k + n) σ.I Γ.centre s)
      (R.last s * saddleReach (d := k + n) σ.I s) :=
  isThinBox_squeezedTimes (d := k + n) hσ R (saddleRoom_le s) (length_le_saddleReach s)

/-- **In the moved boxes the horizontal offsets are within the moved gaps.** -/
theorem abs_offset_lt_of_mem_top
    (h : Γ.IsTopRate (Γ.topPath hj) ρ σ.I s (R.last s))
    (hJ : IsStandardSide (d := k + n) (squeezedTimes (d := k + n) σ.I 0 Γ.centre hσ.smooth R) J
      (Γ.centre s) s) {v : Fin (n + 1) → ℝ}
    (hv : ((Γ.staged (Γ.topPath hj) ξ).point v s, s) ∈ boxFamily
      (movedIntervals ξ (squeezedTimes (d := k + n) σ.I 0 Γ.centre hσ.smooth R) J))
    (r : Fin (k + n)) :
    |Γ.frame s v r.castSucc + (Γ.staged (Γ.topPath hj) ξ).rest v s r.castSucc| <
      (1 - ξ.step 4 s) * saddleRoom (d := k + n) σ.I Γ.centre s + ξ.step 4 s := by
  have hh := abs_height_le_of_mem (P := Γ.topPath hj) (ξ := ξ)
    (Γ.isThinBox_squeezedTimes_top hσ R s) hJ hv
  obtain ⟨h₀, h₁⟩ := ξ.mem_Icc 4 s
  by_cases hθ : ξ.step 4 s = 0
  · simp only [hθ, sub_zero, one_mul, mul_zero, add_zero, zero_mul] at hh ⊢
    rw [Γ.height_staged_eq_frozen] at hh
    rw [Γ.rest_staged_eq_frozen]
    exact (h.2.2 (ξ.pairAt s) v (abs_le.1 hh).1).2 r
  set X := saddleRoom (d := k + n) σ.I Γ.centre s
  have hX₀ : 0 < X := saddleRoom_pos (hσ.notMem_interval s)
  have hX₁ : X ≤ 1 := min_le_left _ _
  rw [rest_staged_of_moving _ _ _ hθ]
  rw [height_staged_of_moving _ _ _ hθ] at hh
  simp only [topPath, Real.smoothTransition.one_of_one_le le_rfl, sub_self, zero_smul, zero_add,
    one_smul, topForm_apply, FunLike.coe_zero, Pi.zero_apply, Pi.smul_apply, lastUnit,
    Pi.single_eq_of_ne (Fin.castSucc_ne_last r), smul_eq_mul, mul_zero, add_zero] at hh ⊢
  have hle := Finset.single_le_sum
    (f := fun r : Fin (k + n) ↦ Γ.frame s v r.castSucc * Γ.frame s v r.castSucc)
    (fun r _ ↦ mul_self_nonneg _) (Finset.mem_univ r)
  have hb := blend_window_le ⟨h₀, h₁⟩ hX₀.le
    (δ := R.last s * saddleReach (d := k + n) σ.I s) (by rw [min_eq_right hX₁]; exact h.2.1.le)
  have hpos : 0 < (1 - ξ.step 4 s) * X + ξ.step 4 s :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h₁) hX₀.le) (h₀.lt_of_ne' hθ)
  refine abs_lt_of_sq_lt_sq ?_ hpos.le
  nlinarith [(abs_le.1 hh).1, sq_pos_of_pos hpos]

/-- **Every stage at the top is thin** in the moved intervals. -/
theorem isThin_staged_top
    (h : ∀ s, Γ.IsTopRate (Γ.topPath hj) ρ σ.I s (R.last s))
    (hJ : ∀ s, IsStandardSide (d := k + n) (squeezedTimes (d := k + n) σ.I 0 Γ.centre hσ.smooth R)
      J (Γ.centre s) s) :
    (Γ.staged (Γ.topPath hj) ξ).IsThin
      (movedIntervals ξ (squeezedTimes (d := k + n) σ.I 0 Γ.centre hσ.smooth R) J) := by
  set I := squeezedTimes (d := k + n) σ.I 0 Γ.centre hσ.smooth R
  have key : ∀ s v, ((Γ.staged (Γ.topPath hj) ξ).point v s, s) ∈
      boxFamily (movedIntervals ξ I J) → ∀ (r : Fin (k + n)) (a : Fin (K r.castSucc + 1)),
      ¬ ((movedIntervals ξ I J r.castSucc).a a s ≤
          (Γ.staged (Γ.topPath hj) ξ).point v s r.castSucc ∧
        (Γ.staged (Γ.topPath hj) ξ).point v s r.castSucc ≤
          (movedIntervals ξ I J r.castSucc).b a s) := fun s v hv r a ↦ by
    have hbox := Γ.isThinBox_squeezedTimes_top hσ R s
    have hr : ¬ k + n ≤ (r : ℕ) + 0 := by omega
    rw [(movedIntervals_castSucc ξ I J r a s).1, (movedIntervals_castSucc ξ I J r a s).2,
      point, Pi.add_apply, Pi.add_apply, centre_staged_castSucc,
      add_assoc ((1 - ξ.step 4 s) * _)]
    exact blend_notMem (ξ.mem_Icc 4 s) (saddleRoom_pos (hσ.notMem_interval s))
      ((I r.castSucc).lt a s) (hbox.others_clear r hr a) ((hJ s).side r.castSucc a)
      (abs_offset_lt_of_mem_top hj hσ R ξ (h s) (hJ s) hv r)
  exact
    { other_notMem := fun s v hv r _ a ↦ key s v hv r a
      fold_notMem := fun s v hv _ r _ a ↦ key s v hv r a
      centre_mem := fun s ↦
        centre_mem_movedIntervals _ ξ (Γ.isThinBox_squeezedTimes_top hσ R s) (hJ s)
      centre_notMem_last := fun s ↦
        centre_notMem_movedIntervals_last _ ξ (Γ.isThinBox_squeezedTimes_top hσ R s) (hJ s) }

/-- **Before the last stage the points in the boxes are over the ball of the lift.** -/
theorem norm_lt_of_mem_box_top
    (h : Γ.IsTopRate (Γ.topPath hj) ρ σ.I s (R.last s))
    (hJ : IsStandardSide (d := k + n) (squeezedTimes (d := k + n) σ.I 0 Γ.centre hσ.smooth R) J
      (Γ.centre s) s) (hθ : ξ.step 4 s = 0) {v : Fin (n + 1) → ℝ}
    (hv : ((Γ.staged (Γ.topPath hj) ξ).point v s, s) ∈ boxFamily
      (movedIntervals ξ (squeezedTimes (d := k + n) σ.I 0 Γ.centre hσ.smooth R) J)) :
    ‖v‖ < ρ s := by
  have hh := abs_height_le_of_mem (P := Γ.topPath hj) (ξ := ξ)
    (Γ.isThinBox_squeezedTimes_top hσ R s) hJ hv
  simp only [hθ, sub_zero, one_mul, mul_zero, add_zero, zero_mul] at hh
  rw [Γ.height_staged_eq_frozen] at hh
  exact (h.2.2 (ξ.pairAt s) v (abs_le.1 hh).1).1

end Stages

/-- **The model of the top index at the origin is thin** in standard intervals about it. -/
theorem isThin_topModel {J : ∀ i, IntSimplex (K i) l} (hc : ∀ s, Γ.centre s = 0)
    (hrest : ∀ v s, Γ.rest v s =
      (∑ r, morseWeight k n j r * Γ.frame s v r.castSucc ^ 2) • lastUnit k n)
    (hbox : ∀ s, ((0 : Fin (k + (n + 1)) → ℝ), s) ∈ boxFamily J)
    (hJ : ∀ s, IsStandardSide (d := k + n) J J (0 : Fin (k + (n + 1)) → ℝ) s) : Γ.IsThin J := by
  have hpoint : ∀ s v (r : Fin (k + n)),
      Γ.point v s r.castSucc = Γ.frame s v r.castSucc := fun s v r ↦ by
    simp [point, hc, hrest, lastUnit]
  have key : ∀ s v, (Γ.point v s, s) ∈ boxFamily J →
      ∀ (r : Fin (k + n)) (a : Fin (K r.castSucc + 1)),
      ¬ ((J r.castSucc).a a s ≤ Γ.point v s r.castSucc ∧
        Γ.point v s r.castSucc ≤ (J r.castSucc).b a s) := fun s v hv r a ⟨ha, hb⟩ ↦ by
    have hh : -3 < ∑ r, morseWeight k n j r * Γ.frame s v r.castSucc ^ 2 := by
      have h : (J (Fin.last (k + n))).a 0 s < Γ.point v s (Fin.last (k + n)) :=
        (hv (Fin.last (k + n))).1
      rw [Γ.point_last, height, hrest, hc] at h
      exact ((hJ s).le_three _).1.trans_lt (by simpa [lastUnit] using h)
    simp only [morseWeight_top (not_le.2 hj), ← Finset.mul_sum] at hh
    have hle := Finset.single_le_sum (f := fun r : Fin (k + n) ↦ Γ.frame s v r.castSucc ^ 2)
      (fun r _ ↦ sq_nonneg _) (Finset.mem_univ r)
    have h1 : |Γ.frame s v r.castSucc| < 1 := abs_lt_of_sq_lt_sq (by linarith) zero_le_one
    rw [hpoint] at ha hb
    obtain ⟨hl, hu⟩ := abs_lt.1 h1
    rcases (hJ s).side r.castSucc a with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
  refine ⟨fun s v hv r _ a ↦ key s v hv r a, fun s v hv _ r _ a ↦ key s v hv r a,
    fun s ↦ by rw [hc]; exact hbox s, fun s a h ↦ ?_⟩
  rw [hc] at h
  rcases (hJ s).side (Fin.last (k + n)) a with ⟨-, h'⟩ | ⟨-, h'⟩ <;>
    linarith [h.1, h.2, show (0 : Fin (k + (n + 1)) → ℝ) (Fin.last (k + n)) = 0 from rfl]

namespace IsThin

variable (hI : Γ.IsThin I)
include hI

/-- **Thin saddles of the top index are placed**: only the height meets the cuts. -/
theorem isPlacedIn_top : Γ.toGraph.IsPlacedIn I :=
  isPlacedIn_of_surjective fun s v hbox i a h₁ h₂ ↦ by
    induction i using Fin.lastCases with
    | last => exact hI.surjective_tangent_last h₁ h₂
    | cast r =>
      exfalso
      by_cases hr : k + n ≤ (r : ℕ) + j
      · refine hI.fold_notMem s v hbox (fun z hz ↦ ?_) r hr a ⟨h₁, h₂⟩
        rw [Γ.eq_zero_of_mem_others_top hj hz, map_zero]
      · exact hI.other_notMem s v hbox r hr a ⟨h₁, h₂⟩

/-- **Their centres are the only horizontal points.** -/
theorem isCentredFamily_top :
    IsCentredFamily (d := k + n) (Γ.toGraph.bordism (hI.isPlacedIn_top hj)) Γ.centre :=
  hI.isCentredFamily_of_isPlacedIn _

end IsThin

end SaddleGraph

end TangleGeneral.Higher

end
