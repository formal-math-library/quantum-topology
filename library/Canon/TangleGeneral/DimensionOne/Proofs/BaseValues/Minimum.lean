import Canon.Tangle.Higher.Point
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Minimum.Bend
import Canon.TangleGeneral.Generation.Proofs.Members.Reading

/-!
# Extrema with exactly vertical ends

The extrema of a turn whose boundary is a product: over the horizontal line in the starting
direction of the turn the curve rises (a minimum) or falls (a maximum) like a parabola, and its
horizontal coordinate is bent to the constants `1/2` and `-1/2` outside the middle. Its framing is
the turn at the critical point and, on the ends, the turn preceded by the straight rotation from
the vertical to the starting direction.

## Main definitions

* `TangleGeneral.DimensionOne.extremumCurve M up`: the framed family of curves of the data `M`.
* `TangleGeneral.DimensionOne.extremum M up h`: its tangles in the cell, all lengths one; a
  minimum for `up = true`.
* `TangleGeneral.DimensionOne.endVector`: the turning vectors of the ends.

## Main results

* `TangleGeneral.DimensionOne.origin_mem_extremum`, `eq_zero_of_velocity_eq_zero`: the origins
  are the horizontal points.
* `TangleGeneral.DimensionOne.turnAt_extremum`: the turns are the given ones.
* `TangleGeneral.DimensionOne.extremum_reindex_M_eq_empty`: the faces missing the curve.
* `TangleGeneral.DimensionOne.mem_extremum_reindex_iff`, `framing_extremum_reindex`: the outer
  faces are two vertical sheets with the framings of the ends.
-/

open Set Function Metric HigherBord HigherTangle TangleGeneral.Generation
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l : ℕ}

/-- One for a true value, minus one for a false one. -/
def signOf (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Signs square to one. -/
theorem signOf_mul_self (b : Bool) : signOf b * signOf b = 1 := by
  cases b <;> simp [signOf]

/-- Signs do not vanish. -/
theorem signOf_ne_zero (b : Bool) : signOf b ≠ 0 := by
  cases b <;> simp [signOf]

/-- The time after which the turn is followed, at a parameter of the minimum. -/
def reach (τ : ℝ) : ℝ :=
  min |τ| (1 / 2)

/-- The parameter clamped to the middle. -/
def middlePart (τ : ℝ) : ℝ :=
  max (-(1 / 2)) (min (1 / 2) τ)

/-- The factor by which velocities are scaled down. -/
def speed (τ : ℝ) : ℝ :=
  max 1 (8 * |τ|)

/-- The time in the turn. -/
def turnTime (τ : ℝ) (t : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (((t : ℝ) - reach τ) / (1 - reach τ))

/-- The horizontal correction of the turning vector. -/
def horizontalWeight (τ : ℝ) (t : unitInterval) : ℝ :=
  max 0 (1 - (t : ℝ) / max (1 / 8) (reach τ)) * (deriv bend τ / speed τ - 1)

/-- The vertical correction of the turning vector. -/
def verticalWeight (τ : ℝ) (t : unitInterval) : ℝ :=
  8 * max 1 (2 * |τ|) / speed τ *
    (max 0 (middlePart τ - (t : ℝ)) + min 0 (middlePart τ + (t : ℝ)))

/-- The scale is positive. -/
theorem speed_pos (τ : ℝ) : 0 < speed τ :=
  lt_max_of_lt_left one_pos

/-- The time lies in the first half. -/
theorem reach_le (τ : ℝ) : reach τ ≤ 1 / 2 :=
  min_le_right _ _

/-- The clamped parameter has the reach as absolute value. -/
theorem abs_middlePart (τ : ℝ) : |middlePart τ| = reach τ := by
  unfold middlePart reach
  rcases le_total 0 τ with h | h
  · rw [max_eq_right ((le_min (by norm_num) h).trans' (by norm_num)), abs_of_nonneg h,
      abs_of_nonneg (le_min (by norm_num) h), min_comm]
  · rw [min_eq_right (h.trans (by norm_num)), abs_of_nonpos h,
      abs_of_nonpos (max_le (by norm_num) h), ← min_neg_neg, neg_neg, min_comm]

/-- Scaling the clamped parameter back gives the parameter. -/
theorem max_mul_middlePart (τ : ℝ) : max 1 (2 * |τ|) * middlePart τ = τ := by
  unfold middlePart
  rcases le_or_gt |τ| (1 / 2) with h | h
  · obtain ⟨h₁, h₂⟩ := abs_le.1 h
    rw [max_eq_left (by linarith), min_eq_right h₂, max_eq_right h₁, one_mul]
  · rw [max_eq_right (by linarith)]
    rcases lt_abs.1 h with h' | h'
    · rw [min_eq_left h'.le, max_eq_right (by norm_num), abs_of_pos (by linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_neg (by linarith)]
      ring

/-- After the reach both corrections vanish. -/
theorem weights_of_reach_le {τ : ℝ} {t : unitInterval} (h : reach τ ≤ t) :
    horizontalWeight τ t = 0 ∧ verticalWeight τ t = 0 := by
  constructor
  · unfold horizontalWeight
    rcases le_or_gt (1 / 8 : ℝ) (reach τ) with h' | h'
    · rw [max_eq_right h', max_eq_left (sub_nonpos.2 ((one_le_div (by linarith)).2 h)), zero_mul]
    · have hτ : |τ| < 1 / 8 := by
        rcases min_lt_iff.1 h' with h'' | h''
        · exact h''
        · norm_num at h''
      have h₈ : 8 * τ ^ 2 < 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg τ]
      have hs : speed τ = 1 := max_eq_left (by linarith)
      rw [deriv_bend_eq_one h₈, hs, div_one, sub_self, mul_zero]
  · obtain ⟨h₁, h₂⟩ := abs_le.1 ((abs_middlePart τ).trans_le h)
    rw [verticalWeight, max_eq_left (sub_nonpos.2 h₂), min_eq_left (by linarith), add_zero,
      mul_zero]

/-- Before the reach the vertical correction does not vanish. -/
theorem verticalWeight_ne_zero {τ : ℝ} {t : unitInterval} (h : (t : ℝ) < reach τ) :
    verticalWeight τ t ≠ 0 := by
  refine mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) ?_) (speed_pos τ).ne') ?_
  · exact (lt_max_of_lt_left one_pos).ne'
  · rcases lt_abs.1 (h.trans_eq (abs_middlePart τ).symm) with h' | h'
    · rw [max_eq_right (by linarith), min_eq_left (by linarith [t.2.1]), add_zero]
      exact (sub_pos.2 h').ne'
    · rw [max_eq_left (by linarith [t.2.1]), min_eq_right (by linarith), zero_add]
      linarith

/-- Before the reach the turn has not started. -/
theorem turnTime_eq_zero {τ : ℝ} {t : unitInterval} (h : (t : ℝ) ≤ reach τ) :
    turnTime τ t = 0 :=
  Set.projIcc_of_le_left zero_le_one
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [reach_le τ]))

variable (M : Member k l) (up : Bool)

/-- The starting direction of the turn as a vector of the box. -/
def startVector (s : ExtSimplex l) : Fin (k + 1) → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) (M.dir s.1) 0

/-- The turning vectors of the minimum, scaled down. -/
def bentDirection (q : ℝ × ExtSimplex l × unitInterval) : Fin (k + 1) → ℝ :=
  M.turn (q.2.1, turnTime q.1 q.2.2) + horizontalWeight q.1 q.2.2 • startVector M q.2.1 +
    (signOf up * verticalWeight q.1 q.2.2) • Pi.single (Fin.last k) 1

/-- The turning vectors of the minimum. -/
def bentLine (q : ℝ × ExtSimplex l × unitInterval) : Fin (k + 1) → ℝ :=
  ((1 - (q.2.2 : ℝ)) * speed q.1 + q.2.2) • bentDirection M up q

/-- The scale of the turning vectors is positive. -/
theorem bentScale_pos (τ : ℝ) (t : unitInterval) : 0 < (1 - (t : ℝ)) * speed τ + t := by
  have h : 1 ≤ speed τ := le_max_left _ _
  nlinarith [t.2.1, t.2.2, mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 h)]

/-- The turning vectors do not vanish. -/
theorem bentLine_ne_zero (q : ℝ × ExtSimplex l × unitInterval) : bentLine M up q ≠ 0 := by
  refine smul_ne_zero (bentScale_pos q.1 q.2.2).ne' fun e ↦ ?_
  rcases le_or_gt (reach q.1) q.2.2 with h | h
  · obtain ⟨h₁, h₂⟩ := weights_of_reach_le h
    simp only [bentDirection, h₁, h₂, mul_zero, zero_smul, add_zero] at e
    exact M.turn_ne_zero _ e
  · have e' := congrFun e (Fin.last k)
    rw [bentDirection, turnTime_eq_zero h.le, M.turn_zero] at e'
    simp [startVector, signOf_ne_zero] at e'
    exact verticalWeight_ne_zero h e'

/-- The turning vectors are continuous. -/
theorem continuous_bentLine : Continuous (bentLine M up) := by
  have hτ : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ q.1 := continuous_fst
  have ht : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ (q.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hr : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ reach q.1 :=
    hτ.abs.min continuous_const
  have hc : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ speed q.1 :=
    continuous_const.max (continuous_const.mul hτ.abs)
  have hT : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ turnTime q.1 q.2.2 :=
    continuous_projIcc.comp ((ht.sub hr).div (continuous_const.sub hr) fun q ↦ by
      linarith [reach_le q.1])
  have hh : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ horizontalWeight q.1 q.2.2 :=
    (continuous_const.max (continuous_const.sub (ht.div (continuous_const.max hr) fun q ↦
      (lt_max_of_lt_left (by norm_num)).ne'))).mul
      ((((contDiff_bend.continuous_deriv (by simp)).comp hτ).div hc fun q ↦
        (speed_pos q.1).ne').sub continuous_const)
  have hm : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ middlePart q.1 :=
    continuous_const.max (continuous_const.min hτ)
  have hv : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ verticalWeight q.1 q.2.2 :=
    ((continuous_const.mul (continuous_const.max (continuous_const.mul hτ.abs))).div hc fun q ↦
      (speed_pos q.1).ne').mul
      ((continuous_const.max (hm.sub ht)).add (continuous_const.min (hm.add ht)))
  have hu : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ startVector M q.2.1 :=
    (M.smooth_dir.continuous.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd))).finSnoc continuous_const
  exact (((continuous_const.sub ht).mul hc).add ht).smul
    (((M.continuous_turn.comp ((continuous_fst.comp continuous_snd).prodMk hT)).add
      (hh.smul hu)).add ((continuous_const.mul hv).smul continuous_const))

/-- The curves of the minimum. -/
def bentPath (q : ℝ × (Fin (l + 1) → ℝ)) : Fin (k + 1) → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) (bend q.1 • M.dir q.2) (signOf up * (4 * q.1 ^ 2))

/-- The curves are smooth. -/
theorem smooth_bentPath : ContDiff ℝ ∞ (bentPath M up) := contDiff_pi.2 fun i ↦ by
  cases i using Fin.lastCases with
  | cast i =>
    simp only [bentPath, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
    exact (contDiff_bend.comp contDiff_fst).mul
      ((contDiff_apply ℝ ℝ i).comp (M.smooth_dir.comp contDiff_snd))
  | last =>
    simp only [bentPath, Fin.snoc_last]
    exact contDiff_const.mul (contDiff_const.mul (contDiff_fst.pow 2))

/-- The parameter of a point. -/
def bentCoord (p : (Fin (k + 1) → ℝ) × (Fin (l + 1) → ℝ)) : ℝ :=
  max (-√(max (signOf up * p.1 (Fin.last k) / 4) 0))
    (min √(max (signOf up * p.1 (Fin.last k) / 4) 0)
      (3 * M.along p * (1 + 2 * √(max (signOf up * p.1 (Fin.last k) / 4) 0))))

/-- The parameter is recovered along the extremum. -/
theorem bentCoord_bentPath (τ : ℝ) (s : ExtSimplex l) :
    bentCoord M up (bentPath M up (τ, s.1), s.1) = τ := by
  have ha : M.along (bentPath M up (τ, s.1), s.1) = bend τ := by
    rw [M.along_val]
    simp only [bentPath, Fin.snoc_castSucc]
    exact (div_eq_iff (M.dotProduct_dir_ne_zero s)).2 (dotProduct_smul _ _ _)
  have hR : √(max (signOf up * bentPath M up (τ, s.1) (Fin.last k) / 4) 0) = |τ| := by
    rw [bentPath, Fin.snoc_last, ← mul_assoc, signOf_mul_self, one_mul,
      mul_div_cancel_left₀ _ four_ne_zero,
      max_eq_left (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [bentCoord, ha, hR]
  exact clamp_eq τ

/-- At time zero the line is the velocity. -/
theorem bentLine_start (τ : ℝ) (s : ExtSimplex l) :
    bentLine M up (τ, s, 0) =
      Fin.snoc (α := fun _ ↦ ℝ) (deriv bend τ • M.dir s.1) (signOf up * (8 * τ)) := by
  have hc := (speed_pos τ).ne'
  have hv : verticalWeight τ 0 = 8 * τ / speed τ := by
    rw [verticalWeight, Icc.coe_zero, sub_zero, add_zero, max_add_min, zero_add,
      div_mul_eq_mul_div,
      mul_assoc, max_mul_middlePart]
  have hh : horizontalWeight τ 0 = deriv bend τ / speed τ - 1 := by
    simp [horizontalWeight]
  have h0 : turnTime τ 0 = 0 := turnTime_eq_zero (le_min (abs_nonneg τ) (by norm_num))
  funext i
  simp only [bentLine, bentDirection, hv, hh, h0, M.turn_zero, Pi.smul_apply, Pi.add_apply,
    startVector, smul_eq_mul, Icc.coe_zero]
  cases i using Fin.lastCases with
  | cast i =>
    simp only [Fin.snoc_castSucc, Pi.single_apply, Fin.castSucc_ne_last, if_false, mul_zero,
      Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  | last =>
    simp only [Fin.snoc_last, Pi.single_eq_same, mul_zero, mul_one, zero_add, add_zero, sub_zero,
      one_mul]
    field_simp

/-- **The framed family of curves of the extremum.** -/
def extremumCurve : Generation.Curve k l where
  path := bentPath M up
  coord := bentCoord M up
  velocity q :=
    Fin.snoc (α := fun _ ↦ ℝ) (deriv bend q.1 • M.dir q.2) (signOf up * (8 * q.1))
  line := bentLine M up
  smooth_path := smooth_bentPath M up
  continuous_coord := by
    have h : Continuous fun p : (Fin (k + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
        √(max (signOf up * p.1 (Fin.last k) / 4) 0) :=
      (((continuous_const.mul ((continuous_apply _).comp continuous_fst)).div_const 4).max
        continuous_const).sqrt
    exact h.neg.max (h.min ((continuous_const.mul M.continuous_along).mul
      (continuous_const.add (continuous_const.mul h))))
  coord_path τ s := bentCoord_bentPath M up τ s
  fderiv_path τ s := by
    have h :=
      ((smooth_bentPath M up).differentiable (by simp) (τ, s.1)).hasFDerivAt.comp_hasDerivAt τ
      ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ s.1))
    refine h.unique (hasDerivAt_pi.2 fun i ↦ ?_)
    cases i using Fin.lastCases with
    | cast i =>
      simp only [bentPath, Function.comp_apply, id_eq, Fin.snoc_castSucc, Pi.smul_apply,
        smul_eq_mul]
      exact ((contDiff_bend.differentiable (by simp) τ).hasDerivAt).mul_const _
    | last =>
      simp only [bentPath, Function.comp_apply, id_eq, Fin.snoc_last]
      refine (((hasDerivAt_pow 2 τ).const_mul 4).const_mul (signOf up)).congr_deriv ?_
      ring
  continuous_line := continuous_bentLine M up
  line_ne_zero := bentLine_ne_zero M up
  line_zero τ s := bentLine_start M up τ s
  line_one τ s := by
    have h1 : turnTime τ 1 = 1 := Set.projIcc_of_right_le zero_le_one
      (by rw [Icc.coe_one, div_self (by linarith [reach_le τ])])
    obtain ⟨hh, hv⟩ := weights_of_reach_le (τ := τ) (t := 1)
      ((reach_le τ).trans (by norm_num))
    simp [bentLine, bentDirection, h1, hh, hv, M.turn_one]

/-- The horizontal coordinates of the curves. -/
theorem extremumCurve_path_castSucc (q : ℝ × (Fin (l + 1) → ℝ)) (i : Fin k) :
    (extremumCurve M up).path q i.castSucc = bend q.1 * M.dir q.2 i := by
  simp [extremumCurve, bentPath]

/-- The height of the curves. -/
theorem extremumCurve_path_last (q : ℝ × (Fin (l + 1) → ℝ)) :
    (extremumCurve M up).path q (Fin.last k) = signOf up * (4 * q.1 ^ 2) := by
  simp [extremumCurve, bentPath]

/-- **The extremum is placed in the standard intervals of the cell.** -/
theorem isPlaced_extremumCurve (h : ∀ (s : ExtSimplex l) i, |M.dir s.1 i| ≤ 1) :
    (extremumCurve M up).IsPlaced fun _ ↦ standardIntervals 1 l where
  avoid τ s _ i j hj := by
    rw [extremumCurve_path_castSucc] at hj ⊢
    have hb : |bend τ * M.dir s.1 i| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_bend_le τ) (h s i) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
    obtain ⟨h₁, h₂⟩ := abs_le.1 hb
    simp only [standardIntervals] at hj ⊢
    match j with
    | 0 => norm_num; linarith
    | 1 => norm_num at hj; linarith
  transverse τ s _ j hj hj' := by
    rw [extremumCurve_path_last] at hj hj'
    simp only [standardIntervals] at hj hj'
    have hτ : τ ≠ 0 := by
      rintro rfl
      match j with
      | 0 => norm_num at hj'
      | 1 => norm_num at hj
    simp [extremumCurve, hτ, signOf_ne_zero]

/-- **The extremum**: a minimum for `up = true`, a maximum for `up = false`. -/
def extremum (h : ∀ (s : ExtSimplex l) i, |M.dir s.1 i| ≤ 1) :
    TangSimplex 0 k 1 (fun _ ↦ 1) l :=
  (extremumCurve M up).tangle (isPlaced_extremumCurve M up h)

variable (h : ∀ (s : ExtSimplex l) i, |M.dir s.1 i| ≤ 1)

/-- At the middle the turning vectors are the turn. -/
theorem bentLine_zero (s : ExtSimplex l) (t : unitInterval) :
    bentLine M up (0, s, t) = M.turn (s, t) := by
  have hr : reach 0 = 0 := by simp [reach]
  obtain ⟨hh, hv⟩ := weights_of_reach_le (τ := 0) (t := t) (hr.trans_le t.2.1)
  have h1 : turnTime 0 t = t := by
    simp [turnTime, hr, Set.projIcc_of_mem _ t.2]
  simp [bentLine, bentDirection, hh, hv, h1, speed]

/-- The origin lies on the extremum. -/
theorem origin_mem_extremum (s : ExtSimplex l) :
    (((0 : Fin 0 → ℝ), (0 : Fin (k + 1) → ℝ), s) : Total 0 (k + 1) l) ∈
      (extremum M up h).M := by
  refine (extremumCurve M up).mem_carrier_iff.2 ⟨fun i ↦ ?_, 0, funext fun i ↦ ?_⟩
  · simp only [standardIntervals, Fin.val_zero, Fin.val_last]
    norm_num
  · change (0 : ℝ) = _
    cases i using Fin.lastCases with
    | cast i => rw [extremumCurve_path_castSucc, bend_eq_self (by norm_num), zero_mul]
    | last => rw [extremumCurve_path_last]; simp

/-- The last velocity vanishes only at the parameter zero, the point at the origin. -/
theorem eq_zero_of_velocity_eq_zero {τ : ℝ} {σ : Fin (l + 1) → ℝ}
    (e : (extremumCurve M up).velocity (τ, σ) (Fin.last k) = 0) : τ = 0 := by
  simpa [extremumCurve, signOf_ne_zero] using e

/-- **The turns of the extremum of a turn are that turn.** -/
theorem turnAt_extremum (u : (Fin (l + 1) → ℝ) → Fin k → ℝ) (hu : ContDiff ℝ ∞ u)
    (B : C(ExtSimplex l, Turn 0 k))
    (hB : ∀ (s : ExtSimplex l) i,
      ((Turn.start (B s)).1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i.castSucc) =
        u s.1 i)
    (h : ∀ (s : ExtSimplex l) i, |u s.1 i| ≤ 1)
    (p : HorizontalPoint (extremum (Member.ofTurn u hu (fun _ ↦ 0) contDiff_const B hB) up h)) :
    turnAt _ p = B p.1.1.2 := by
  refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
  change tangentLift _ (p.1, t) = (B p.1.1.2).1 t
  refine ((extremumCurve _ up).tangentLift_tangle (isPlaced_extremumCurve _ up h) p.1 t).trans
    (Subtype.ext ?_)
  have hp :=
    ((extremumCurve (Member.ofTurn u hu (fun _ ↦ 0) contDiff_const B hB) up).horizontal_iff
    (isPlaced_extremumCurve _ up h) p.1).1 p.2
  simp only [extremumCurve, Fin.snoc_last, mul_eq_zero, signOf_ne_zero, OfNat.ofNat_ne_zero,
    false_or] at hp
  change ‖boxVector (bentLine _ up (bentCoord _ up _, _, t))‖⁻¹ •
    boxVector (bentLine _ up (bentCoord _ up _, _, t)) = _
  rw [hp, bentLine_zero, show (Member.ofTurn u hu (fun _ ↦ 0) contDiff_const B hB).turn
      (p.1.1.2, t) =
        fun i ↦ ((B p.1.1.2).1 t : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i)
      from rfl, boxVector_eq, norm_eq_of_mem_sphere, inv_one, one_smul]

/-- The start of a turn has coordinates of absolute value at most one. -/
theorem abs_start_le (γ : Turn 0 k) (i : Fin (k + 1)) :
    |((Turn.start γ).1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i)| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans_eq (norm_eq_of_mem_sphere _)

/-- The turning vectors of the end with the given sign. -/
def endVector (b : Bool) (s : ExtSimplex l) (t : unitInterval) : Fin (k + 1) → ℝ :=
  if (t : ℝ) ≤ 1 / 2 then
    (2 * (t : ℝ)) • startVector M s +
      ((1 - 2 * (t : ℝ)) * signOf b) • Pi.single (Fin.last k) 1
  else M.turn (s, Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1))

/-- **On the ends the turning vectors are positive multiples of those of the ends.** -/
theorem bentLine_end {τ : ℝ} (hτ : 1 / 2 ≤ |τ|) (s : ExtSimplex l) (t : unitInterval) :
    bentLine M up (τ, s, t) =
      ((1 - (t : ℝ)) * speed τ + t) • endVector M (decide (0 < τ) == up) s t := by
  refine congrArg (_ • ·) ?_
  have hr : reach τ = 1 / 2 := min_eq_right hτ
  have hT : turnTime τ t = Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) := by
    unfold turnTime
    rw [hr]
    congr 1
    ring
  unfold bentDirection endVector
  dsimp only
  by_cases ht : (t : ℝ) ≤ 1 / 2
  swap
  · obtain ⟨hh, hv⟩ := weights_of_reach_le (τ := τ) (t := t) (hr ▸ (not_le.1 ht).le)
    rw [if_neg ht, hT, hh, hv, mul_zero, zero_smul, zero_smul, add_zero, add_zero]
  rw [if_pos ht]
  by_cases hb : decide (0 < τ) = true
  all_goals
    have hh : horizontalWeight τ t = 2 * (t : ℝ) - 1 := by
      rw [horizontalWeight, hr, max_eq_right (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2),
        deriv_bend_eq_zero hτ, zero_div, zero_sub, max_eq_right (by rw [sub_nonneg]; linarith)]
      ring
    have hc : speed τ = 8 * |τ| := max_eq_right (by linarith)
    rw [turnTime_eq_zero (hr ▸ ht), M.turn_zero, hh, verticalWeight, hc,
      max_eq_right (by linarith : (1 : ℝ) ≤ 2 * |τ|)]
  · have hτ0 : 0 < τ := of_decide_eq_true hb
    rw [hb]
    rw [abs_of_pos hτ0] at hτ ⊢
    rw [middlePart, min_eq_left hτ, max_eq_right (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
      max_eq_right (by linarith), min_eq_left (by linarith [t.2.1])]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, startVector, smul_eq_mul]
    cases up <;> simp [signOf] <;> field_simp <;> ring
  · have hτ0 : τ ≤ 0 := not_lt.1 fun h ↦ hb (decide_eq_true h)
    rw [Bool.not_eq_true] at hb
    rw [hb]
    rw [abs_of_nonpos hτ0] at hτ ⊢
    rw [middlePart, min_eq_right (by linarith : τ ≤ 1 / 2),
      max_eq_left (by linarith : τ ≤ -(1 / 2)),
      max_eq_left (by linarith [t.2.1] : -(1 / 2) - (t : ℝ) ≤ 0),
      min_eq_right (by linarith : -(1 / 2) + (t : ℝ) ≤ 0)]
    have hne : τ ≠ 0 := by linarith
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, startVector, smul_eq_mul]
    cases up <;> simp [signOf] <;> field_simp <;> ring

variable {kk : Fin (k + 1) → ℕ} (g : ∀ i, Fin (kk i + 1) →o Fin 2)

/-- The selection of the last intervals is the outer one on the given side. -/
def IsOuter (b : Bool) : Prop :=
  bif b then g (Fin.last k) 0 = 1 else g (Fin.last k) (Fin.last _) = 0

/-- Selected intervals of the cell contain a point only between their outer end points. -/
theorem mem_box_reindex {x : Fin (k + 1) → ℝ} {s : ExtSimplex l}
    (hx : (x, s) ∈ boxFamily fun i ↦ (standardIntervals 1 l).reindex (g i)) (i : Fin (k + 1)) :
    4 * ((g i 0 : ℕ) : ℝ) - 3 < x i ∧ x i < 4 * ((g i (Fin.last _) : ℕ) : ℝ) - 1 := by
  simpa [boxFamily, standardIntervals, IntSimplex.reindex] using hx i

/-- On an outer selection the last coordinate is beyond one on its side. -/
theorem one_lt_of_isOuter {b : Bool} (hg : IsOuter g b) {x : Fin (k + 1) → ℝ} {s : ExtSimplex l}
    (hx : (x, s) ∈ boxFamily fun i ↦ (standardIntervals 1 l).reindex (g i)) :
    1 < signOf b * x (Fin.last k) := by
  obtain ⟨h₁, h₂⟩ := mem_box_reindex g hx (Fin.last k)
  cases b
  · rw [show g (Fin.last k) (Fin.last _) = 0 from hg] at h₂
    norm_num [signOf] at h₂ ⊢
    linarith
  · rw [show g (Fin.last k) 0 = 1 from hg] at h₁
    norm_num [signOf] at h₁ ⊢
    linarith

/-- **The faces that miss the extremum are empty**: those which lose a space coordinate or are
on the other side. -/
theorem extremum_reindex_M_eq_empty
    (hg : (∃ i : Fin k, g i.castSucc 0 = 1 ∨ g i.castSucc (Fin.last _) = 0) ∨
      IsOuter g (!up)) :
    ((extremum M up h).reindex g).M = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  rw [extremum, Generation.Curve.tangle_reindex] at hx
  obtain ⟨hbox, τ, hτ⟩ := (extremumCurve M up).mem_carrier_iff.1 hx
  have hb := mem_box_reindex g (x := x.2.1) (s := x.2.2) hbox
  rcases hg with ⟨i, hi⟩ | hg
  · have hp := congrFun hτ i.castSucc
    rw [extremumCurve_path_castSucc] at hp
    have habs : |x.2.1 i.castSucc| ≤ 1 / 2 := by
      rw [hp, abs_mul]
      exact (mul_le_mul (abs_bend_le τ) (h x.2.2 i) (abs_nonneg _) (by norm_num)).trans_eq
        (mul_one _)
    obtain ⟨h₁, h₂⟩ := abs_le.1 habs
    rcases hi with hi | hi
    · have := (hb i.castSucc).1
      rw [hi] at this
      norm_num at this
      linarith
    · have := (hb i.castSucc).2
      rw [hi] at this
      norm_num at this
      linarith
  · have h1 := one_lt_of_isOuter g hg (x := x.2.1) (s := x.2.2) hbox
    rw [congrFun hτ (Fin.last k), extremumCurve_path_last] at h1
    cases up <;> simp [signOf] at h1 <;> nlinarith [sq_nonneg τ]

/-- On an outer face every point of the extremum is on an end. -/
theorem half_le_abs {x : Fin (k + 1) → ℝ} {s : ExtSimplex l} {τ : ℝ}
    (hg : IsOuter g up)
    (hx : (x, s) ∈ boxFamily fun i ↦ (standardIntervals 1 l).reindex (g i))
    (hτ : x = (extremumCurve M up).path (τ, s.1)) : 1 / 2 < |τ| := by
  have h1 := one_lt_of_isOuter g hg hx
  rw [hτ, extremumCurve_path_last, ← mul_assoc, signOf_mul_self, one_mul] at h1
  rw [← sq_abs] at h1
  nlinarith [abs_nonneg τ]

/-- The bend on an end. -/
theorem bend_end {τ : ℝ} (hτ : 1 / 2 ≤ |τ|) : bend τ = signOf (decide (0 < τ)) / 2 := by
  rcases le_abs'.1 hτ with h | h
  · rw [bend_of_le_neg_half h, decide_eq_false (by linarith)]
    norm_num [signOf]
  · rw [bend_of_half_le h, decide_eq_true (by linarith)]
    norm_num [signOf]

/-- **The outer faces are two vertical sheets.** -/
theorem mem_extremum_reindex_iff (hg : IsOuter g up) (x : Total 0 (k + 1) l) :
    x ∈ ((extremum M up h).reindex g).M ↔
      x.2 ∈ boxFamily (fun i ↦ (standardIntervals 1 l).reindex (g i)) ∧
        ∃ b : Bool, ∀ i : Fin k, x.2.1 i.castSucc = signOf b / 2 * M.dir x.2.2.1 i := by
  rw [extremum, Generation.Curve.tangle_reindex]
  refine ((extremumCurve M up).mem_carrier_iff).trans (and_congr_right fun hbox ↦ ?_)
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨decide (0 < τ), fun i ↦ ?_⟩
    rw [hτ, extremumCurve_path_castSucc,
      bend_end (half_le_abs M up g hg (x := x.2.1) (s := x.2.2) hbox hτ).le]
  · rintro ⟨b, hb⟩
    have h1 := one_lt_of_isOuter g hg (x := x.2.1) (s := x.2.2) hbox
    have hsq : 1 / 2 ≤ √(signOf up * x.2.1 (Fin.last k) / 4) :=
      Real.le_sqrt_of_sq_le (by linarith)
    refine ⟨signOf b * √(signOf up * x.2.1 (Fin.last k) / 4), funext fun i ↦ ?_⟩
    cases i using Fin.lastCases with
    | cast i =>
      rw [extremumCurve_path_castSucc, hb i]
      cases b
      · simp only [signOf, Bool.false_eq_true, if_false] at hsq ⊢
        rw [bend_of_le_neg_half (by linarith)]
        ring
      · simp only [signOf, if_true] at hsq ⊢
        rw [bend_of_half_le (by linarith)]
    | last =>
      rw [extremumCurve_path_last, mul_pow, sq (signOf b), signOf_mul_self, one_mul,
        Real.sq_sqrt (by linarith), mul_div_cancel₀ _ four_ne_zero, ← mul_assoc,
        signOf_mul_self,
        one_mul]

/-- Nonzero multiples have the same hyperplane. -/
theorem normalPlane_smul {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))} {c : ℝ} (hc : c ≠ 0)
    (hv : v ≠ 0) (hcv : c • v ≠ 0) :
    Generation.Curve.normalPlane hcv = Generation.Curve.normalPlane hv := by
  have e : (ℝ ∙ (c • v)) = (ℝ ∙ v) := Submodule.span_singleton_smul_eq (Ne.isUnit hc) v
  refine Subtype.ext ?_
  change (ℝ ∙ (c • v))ᗮ.starProjection = (ℝ ∙ v)ᗮ.starProjection
  simp only [e]

/-- The vectors of the ends do not vanish. -/
theorem boxVector_endVector_ne_zero (b : Bool) (s : ExtSimplex l) (t : unitInterval) :
    boxVector (endVector M b s t) ≠ 0 := by
  have key : ∀ τ : ℝ, 1 / 2 ≤ |τ| →
      boxVector (endVector M (decide (0 < τ) == true) s t) ≠ 0 := by
    intro τ hτ e
    refine (extremumCurve M true).boxVector_line_ne_zero (τ, s, t) ?_
    change boxVector (bentLine M true (τ, s, t)) = 0
    rw [bentLine_end M true hτ, ← boxVectorL_apply, map_smul, boxVectorL_apply, e, smul_zero]
  cases b
  · have := key (-1) (by norm_num)
    rwa [decide_eq_false (by norm_num)] at this
  · have := key 1 (by norm_num)
    rwa [decide_eq_true (by norm_num)] at this

/-- **The framing of the outer faces is that of the ends**: at the end on the side `b` the
velocity points to the side `b == up` of the last coordinate. -/
theorem framing_extremum_reindex (hg : IsOuter g up) (s : ExtSimplex l) (t : unitInterval)
    (v : fibre ((extremum M up h).reindex g).M s) :
    ∃ b : Bool, (∀ i : Fin k, v.1 (Sum.inr i.castSucc) = signOf b / 2 * M.dir s.1 i) ∧
      (((extremum M up h).reindex g).framing s).toFun v t =
        Generation.Curve.normalPlane (boxVector_endVector_ne_zero M (b == up) s t) := by
  have hbox : ((fun i ↦ v.1 (Sum.inr i)), s) ∈
      boxFamily fun i ↦ (standardIntervals 1 l).reindex (g i) :=
    ((extremum M up h).reindex g).subset_box _ v.2
  obtain ⟨τ, hτ⟩ := ((extremumCurve M up).mem_carrier_iff.1 v.2.1).2
  replace hτ : (fun i ↦ v.1 (Sum.inr i)) = (extremumCurve M up).path (τ, s.1) := hτ
  have hhalf := (half_le_abs M up g hg hbox hτ).le
  refine ⟨decide (0 < τ), fun i ↦ ?_, ?_⟩
  · rw [congrFun hτ i.castSucc, extremumCurve_path_castSucc, bend_end hhalf]
  · have hcoord : (extremumCurve M up).coord (fun i ↦ v.1 (Sum.inr i), s.1) = τ := by
      rw [hτ, (extremumCurve M up).coord_path]
    change Generation.Curve.normalPlane
      ((extremumCurve M up).boxVector_line_ne_zero
        ((extremumCurve M up).coord (fun i ↦ v.1 (Sum.inr i), s.1), s, t)) = _
    have e : boxVector ((extremumCurve M up).line
        ((extremumCurve M up).coord (fun i ↦ v.1 (Sum.inr i), s.1), s, t)) =
        ((1 - (t : ℝ)) * speed τ + t) •
          boxVector (endVector M (decide (0 < τ) == up) s t) := by
      rw [hcoord, show (extremumCurve M up).line (τ, s, t) = _ from bentLine_end M up hhalf s t,
        ← boxVectorL_apply, map_smul, boxVectorL_apply]
    rw [Generation.Curve.normalPlane_congr (hw := smul_ne_zero (bentScale_pos τ t).ne'
      (boxVector_endVector_ne_zero M _ s t)) e]
    exact normalPlane_smul (bentScale_pos τ t).ne' _ _

end TangleGeneral.DimensionOne
