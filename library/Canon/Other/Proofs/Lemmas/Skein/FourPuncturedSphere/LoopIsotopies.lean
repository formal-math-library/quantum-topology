import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.Windings

/-!
# The standard curves as curves of the pillowcase

The loops around two neighbouring punctures are the axes of the pillowcase, the small loops and
the loop around everything those around its corners, and the half twists take the axes to the two
lines of slope `±1`, of which the rising one is an ellipse around the two outer punctures through
the middle of the model.

## Main definitions

* `Canon.Skein.FourPuncturedSphere.diagonalLoop`: the ellipse around the two outer punctures.

## Main results

* `Canon.Skein.FourPuncturedSphere.skein_axisCurve`, `Canon.Skein.FourPuncturedSphere.skein_crossCurve`
* `Canon.Skein.FourPuncturedSphere.twistHom_zero_pairLoop_one`
* `Canon.Skein.FourPuncturedSphere.twistHom_one_pairLoop_zero`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function

namespace Canon.Skein.FourPuncturedSphere

open Canon.QuantumCommutation Canon.PlatModel

/-- The ellipse around `(-1, -1)` and `(1, 1)` with vertical semi-diameter `1/2`. -/
def diagonalLoop : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane :=
  planeCurve (ellipsePoint 0 (5 / 4, 5 / 4) (0, 1 / 2)) (contDiff_ellipsePoint _ _ _)
    (fun t => by
      have h := sin_sq_add_cos_sq (2 * π * t)
      refine mem_markedPlane.2 ⟨?_, fun i e => ?_⟩
      · simp [ellipsePoint]; linarith [sin_le_one (2 * π * t)]
      · fin_cases i <;> simp [ellipsePoint, puncture, Prod.ext_iff] at e <;>
          nlinarith [e.1, e.2])
    (periodic_ellipsePoint _ _ _)
    (ellipsePoint_injective (by norm_num)) (deriv_ellipsePoint_ne (by norm_num))

/-- The semi-axes of a thin ellipse around the two punctures that a half twist exchanges. -/
def thinRadii : Fin 2 → ℝ × ℝ := ![(21 / 20, 1 / 5), (1 / 5, 21 / 20)]

lemma thinRadii_pos (v : Fin 2) : 0 < (thinRadii v).1 ∧ 0 < (thinRadii v).2 := by
  fin_cases v <;> norm_num [thinRadii]

/-- The thin ellipse around the two punctures that a half twist exchanges. -/
def thinLoop (v : Fin 2) : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane :=
  planeCurve (ellipsePoint (centre v) ((thinRadii v).1, 0) (0, (thinRadii v).2))
    (contDiff_ellipsePoint _ _ _)
    (fun t => by
      have h := sin_sq_add_cos_sq (2 * π * t)
      refine mem_markedPlane.2 ⟨?_, fun i e => ?_⟩
      · fin_cases v <;> simp [ellipsePoint, centre, thinRadii] <;>
          linarith [sin_le_one (2 * π * t), neg_one_le_cos (2 * π * t)]
      · fin_cases v <;> fin_cases i <;>
          simp [ellipsePoint, centre, thinRadii, puncture, Prod.ext_iff] at e <;>
          nlinarith [e.1, e.2])
    (periodic_ellipsePoint _ _ _)
    (ellipsePoint_injective (by simp [(thinRadii_pos v).1.ne', (thinRadii_pos v).2.ne']))
    (deriv_ellipsePoint_ne (by simp [(thinRadii_pos v).1.ne', (thinRadii_pos v).2.ne']))

lemma winds_diagonalLoop {i : Fin 3} (hi : i ≠ 1) :
    Winds (offset i) fun t => (diagonalLoop t : ℝ × ℝ) :=
  winds_ellipsePoint i (fun t => (diagonalLoop t).2) rfl (by norm_num)
    (by fin_cases i <;> simp at hi <;> norm_num [puncture])
    (by fin_cases i <;> simp at hi <;> norm_num [puncture])
    (by fin_cases i <;> simp at hi <;> norm_num [puncture])

lemma winds_thinLoop {v : Fin 2} {i : Fin 3} (hi : swapped v i ≠ i) :
    Winds (offset i) fun t => (thinLoop v t : ℝ × ℝ) := by
  refine winds_ellipsePoint i (fun t => (thinLoop v t).2) rfl (thinRadii_pos v).2 ?_ ?_ ?_
  all_goals
    fin_cases v <;> fin_cases i <;> simp [swapped, Equiv.swap_apply_def] at hi <;>
      norm_num [centre, thinRadii, puncture]

lemma winds_pairLoop {v : Fin 2} {i : Fin 3} (hi : swapped v i ≠ i) :
    Winds (offset i) fun t => (pairLoop v t : ℝ × ℝ) := by
  refine winds_ellipsePoint i (fun t => (pairLoop v t).2) rfl (by norm_num) ?_ ?_ ?_
  all_goals
    fin_cases v <;> fin_cases i <;> simp [swapped, Equiv.swap_apply_def] at hi <;>
      norm_num [centre, puncture]

/-- A point off the part `x ≥ 1` of the antidiagonal is off the lower middle ray. -/
lemma middle_avoid_below {p : ℝ × ℝ} (hp : -(3 / 2) < p.1 - p.2) (h : p.1 + p.2 = 0 → p.1 < 1) :
    ¬((levelCoord p).1 = 0 ∧ 0 ≤ (-1 : ℝ) * (levelCoord p).2) := fun ⟨a, b⟩ => by
  rw [levelCoord_snd, a] at b
  have hu : p.1 + p.2 = 0 := by rw [levelCoord_fst] at a; linarith
  have := (log_nonneg_iff (by linarith)).1
    (show 0 ≤ log (2 / 7 * (p.1 - p.2 + 3 / 2)) by linarith)
  linarith [h hu]

/-- A point off the part `x ≤ 1` of the antidiagonal is off the upper middle ray. -/
lemma middle_avoid_above {p : ℝ × ℝ} (hp : -(3 / 2) < p.1 - p.2) (h : p.1 + p.2 = 0 → 1 < p.1) :
    ¬((levelCoord p).1 = 0 ∧ 0 ≤ (1 : ℝ) * (levelCoord p).2) := fun ⟨a, b⟩ => by
  rw [levelCoord_snd, a] at b
  have hu : p.1 + p.2 = 0 := by rw [levelCoord_fst] at a; linarith
  have := (log_nonpos_iff (by linarith)).1
    (show log (2 / 7 * (p.1 - p.2 + 3 / 2)) ≤ 0 by linarith)
  linarith [h hu]

lemma twistCutoff_facts (s : ℝ) :
    cos (π * twistCutoff s) ^ 2 + sin (π * twistCutoff s) ^ 2 = 1 ∧
      0 ≤ sin (π * twistCutoff s) ∧ (s ≤ 5 / 4 → cos (π * twistCutoff s) = -1) ∧
      (2 ≤ s → cos (π * twistCutoff s) = 1) := by
  have h₀ : 0 ≤ twistCutoff s := smoothTransition.nonneg _
  have h₁ : twistCutoff s ≤ 1 := smoothTransition.le_one _
  refine ⟨cos_sq_add_sin_sq _, sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (mul_le_of_le_one_right pi_pos.le h₁), fun h => ?_, fun h => ?_⟩
  · rw [twistCutoff, smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith),
      mul_one, cos_pi]
  · rw [twistCutoff, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), mul_zero, cos_zero]

lemma rotation_far {x C S : ℝ} (hx : 1 ≤ x) (hCS : C ^ 2 + S ^ 2 = 1) (hS : 0 ≤ S)
    (hnear : x ^ 2 + (1 - x) ^ 2 ≤ 5 / 4 → C = -1) (hfar : 2 ≤ x ^ 2 + (1 - x) ^ 2 → C = 1)
    (h₁ : 4 / 5 ≤ x * C + (1 - x) * S) (h₂ : x * C + (1 - x) * S ≤ 6 / 5)
    (h₃ : -(1 / 20) ≤ -x * S + (1 - x) * C) : False := by
  rcases le_or_gt 2 (x ^ 2 + (1 - x) ^ 2) with h | h
  · rw [hfar h] at hCS h₂
    have : S = 0 := sq_eq_zero_iff.1 (by linarith)
    rw [this] at h₂
    nlinarith
  rcases le_or_gt C 0 with hC | hC
  · nlinarith [mul_nonneg (sub_nonneg.2 hx) hS]
  have hs : 1 / 10 < x - 1 := by
    by_contra! hle
    have := hnear (by nlinarith)
    linarith
  have : 1 ≤ C + S := by nlinarith [mul_nonneg hC.le hS]
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 this)]

lemma rotation_near {x C S : ℝ} (hx : -(3 / 4) < x) (hx' : x ≤ 1) (hCS : C ^ 2 + S ^ 2 = 1)
    (hS : 0 ≤ S) (hnear : x ^ 2 + (1 - x) ^ 2 ≤ 5 / 4 → C = -1)
    (h : 4 / 5 ≤ x * C - (1 - x) * S) : False := by
  rcases le_or_gt (x ^ 2 + (1 - x) ^ 2) (5 / 4) with h' | h'
  · rw [hnear h'] at hCS h
    nlinarith [mul_nonneg (sub_nonneg.2 hx') hS]
  have hx0 : x < 0 := by by_contra! h0; nlinarith
  have : -1 ≤ C := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hx') hS]

lemma planeTwist_neg_planeTwist (c : ℝ × ℝ) (k : ℤ) (p : ℝ × ℝ) :
    planeTwist c (-k) (planeTwist c k p) = p := by
  rw [planeTwist_planeTwist, neg_add_cancel]; exact twistFun_zero _ _

/-- The twisted thin ellipses cross the antidiagonal on the side of the middle. -/
lemma twist_thinLoop_cases (v : Fin 2) {k : ℤ} (hk : k = 1 ∨ k = -1) (t : ℝ)
    (hu : (twistMap v k (thinLoop v.rev t) : ℝ × ℝ).1 +
      (twistMap v k (thinLoop v.rev t) : ℝ × ℝ).2 = 0) :
    if (v = 0 ↔ k = 1) then (twistMap v k (thinLoop v.rev t) : ℝ × ℝ).1 < 1
    else 1 < (twistMap v k (thinLoop v.rev t) : ℝ × ℝ).1 := by
  have hp := (mem_markedPlane.1 (twistMap v k (thinLoop v.rev t)).2).1
  have hq := (planeTwist_neg_planeTwist (centre v) k (thinLoop v.rev t)).symm
  change (thinLoop v.rev t : ℝ × ℝ) =
    planeTwist (centre v) (-k) (twistMap v k (thinLoop v.rev t) : ℝ × ℝ) at hq
  set p := (twistMap v k (thinLoop v.rev t) : ℝ × ℝ)
  have hy : p.2 = -p.1 := by linarith
  obtain ⟨hCS, hS, hnear, hfar⟩ := twistCutoff_facts (p.1 ^ 2 + (1 - p.1) ^ 2)
  have e₁ := congrArg Prod.fst hq
  have e₂ := congrArg Prod.snd hq
  have c₁ := cos_le_one (2 * π * t)
  have c₂ := neg_one_le_cos (2 * π * t)
  have s₁ := sin_le_one (2 * π * t)
  have s₂ := neg_one_le_sin (2 * π * t)
  fin_cases v <;> rcases hk with rfl | rfl <;>
    simp [thinLoop, ellipsePoint, centre, thinRadii, planeTwist_apply, twistFun, hy, neg_add_eq_sub,
      show (p.1 - 1) ^ 2 + p.1 ^ 2 = p.1 ^ 2 + (1 - p.1) ^ 2 by ring] at e₁ e₂ ⊢ <;>
    by_contra! hx
  · exact rotation_far hx hCS hS hnear hfar (by linarith) (by linarith) (by linarith)
  · exact rotation_near (by linarith) hx hCS hS hnear (by linarith)
  · exact rotation_near (by linarith) hx hCS hS hnear (by linarith)
  · exact rotation_far hx hCS hS hnear hfar (by linarith) (by linarith) (by linarith)

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- A function that sees a puncture and keeps to one side does not wind. -/
lemma not_winds_of_re {j : Fin 3} {f : ℝ × ℝ → ℂ} (hf : Sees j f)
    (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane) {κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    (h : ∀ t, 0 < κ * (f (γ t)).re) : ¬Winds f fun t => (γ t : ℝ × ℝ) := by
  refine not_winds_of_slit ?_ (fun t => congrArg Subtype.val (γ.periodic t)) (u := (κ : ℂ))
    (by rcases hκ with rfl | rfl <;> simp) fun t => .inl ?_
  · exact ContinuousOn.comp_continuous (g := f)
      (fun p hp => (hf p (mem_markedPlane.1 hp).1).1.continuousWithinAt)
      (continuous_subtype_val.comp γ.contMDiff_toFun.continuous) fun t => (γ t).2
  · simpa using h t

/-- The thin ellipse around two punctures has the skein of the circle around them. -/
lemma skein_thinLoop (v : Fin 2) :
    (thinLoop v).skein orientation R A = (pairLoop v).skein orientation R A := by
  have hs : ∀ t, |cos (2 * π * t) + sin (2 * π * t)| < 3 / 2 := fun t => by
    refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
    nlinarith [sin_sq_add_cos_sq (2 * π * t), sq_nonneg (cos (2 * π * t) - sin (2 * π * t))]
  set s : ℝ := if v = 0 then 1 else -1 with hsdef
  set j : Fin 3 := if v = 0 then 0 else 2 with hjdef
  have h1 : s = 1 ∨ s = -1 := by fin_cases v <;> simp [hsdef]
  have h2 : levelCoord (puncture j) = (-s, 0) := by
    rw [levelCoord_puncture]; fin_cases v <;> norm_num [hsdef, hjdef]
  have w1 : swapped v 1 ≠ 1 := by fin_cases v <;> decide
  have wj : swapped v j ≠ j := by fin_cases v <;> simp [hjdef] <;> decide
  have chart := isCutChart_sideChart h1 h2 (sees_offset 1) (sees_offset j)
  refine chart.skein_eq_of_winds chart (fun t => ?_) (fun t => ?_) (winds_thinLoop w1)
    (winds_thinLoop wj) (winds_pairLoop w1) (winds_pairLoop wj)
  · refine exists_sideChart_eq h1 h2 (thinLoop v t) fun ⟨_, e⟩ => ?_
    rw [levelCoord_fst, hsdef] at e
    fin_cases v <;> simp [thinLoop, centre, thinRadii, ellipsePoint] at e <;>
      linarith [cos_le_one (2 * π * t), neg_one_le_cos (2 * π * t), sin_le_one (2 * π * t),
        neg_one_le_sin (2 * π * t)]
  · refine exists_sideChart_eq h1 h2 (pairLoop v t) fun ⟨_, e⟩ => ?_
    rw [levelCoord_fst, hsdef] at e
    obtain ⟨a, b⟩ := abs_lt.1 (hs t)
    fin_cases v <;> simp [pairLoop, roundLoop, centre, ellipsePoint] at e <;> linarith

/-- The horizontal axis is the loop around `(-1, -1)` and `(1, -1)`. -/
theorem skein_axisCurve :
    isPillowMap_pillowMap.axisCurve.skein orientation R A =
      (pairLoop 0).skein orientation R A := by
  have h2 : levelCoord (puncture 0) = (-1, 0) := by norm_num [levelCoord_puncture]
  refine ((isCutChart_sideChart (.inl rfl) h2 (sees_levelOffset 1) (sees_levelOffset 0)
    ).skein_eq_of_winds (isCutChart_sideChart (.inl rfl) h2 (sees_offset 1) (sees_offset 0))
    (fun t => ?_) (fun t => ?_) (winds_axisCurve 1 (by decide)) (winds_axisCurve 0 (by decide))
    (winds_pairLoop (by decide)) (winds_pairLoop (by decide)))
  · refine exists_sideChart_eq (.inl rfl) h2 _ fun ⟨e₁, e₂⟩ => ?_
    have e := (curve_level_snd isPillowPath_axisLine t).1 e₁
    rw [pillow_curve_level, one_mul] at e₂
    obtain ⟨-, -, -, b₄, -, b₆⟩ := line_bounds
    obtain ⟨x, rfl | rfl, -, hs⟩ := axisLine_zero e <;> rw [hs] at e₂ <;> linarith
  · refine exists_sideChart_eq (.inl rfl) h2 (pairLoop 0 t) fun ⟨_, e⟩ => ?_
    rw [levelCoord_fst] at e
    simp [pairLoop, roundLoop, centre, ellipsePoint] at e
    nlinarith [sin_sq_add_cos_sq (2 * π * t), sq_nonneg (cos (2 * π * t) - sin (2 * π * t))]

/-- The vertical axis is the loop around `(1, -1)` and `(1, 1)`. -/
theorem skein_crossCurve :
    isPillowMap_pillowMap.crossCurve.skein orientation R A =
      (pairLoop 1).skein orientation R A := by
  have h2 : levelCoord (puncture 2) = (- -1, 0) := by norm_num [levelCoord_puncture]
  refine ((isCutChart_sideChart (.inr rfl) h2 (sees_levelOffset 1) (sees_levelOffset 2)
    ).skein_eq_of_winds (isCutChart_sideChart (.inr rfl) h2 (sees_offset 1) (sees_offset 2))
    (fun t => ?_) (fun t => ?_) (winds_crossCurve 1 (by decide)) (winds_crossCurve 2 (by decide))
    (winds_pairLoop (by decide)) (winds_pairLoop (by decide)))
  · refine exists_sideChart_eq (.inr rfl) h2 _ fun ⟨e₁, e₂⟩ => ?_
    have e := (curve_level_snd isPillowPath_crossLine t).1 e₁
    rw [pillow_curve_level] at e₂
    obtain ⟨b₁, -, b₃, -⟩ := line_bounds
    obtain ⟨y, rfl | rfl, -, hs⟩ := crossLine_zero e <;> rw [hs] at e₂ <;> linarith
  · refine exists_sideChart_eq (.inr rfl) h2 (pairLoop 1 t) fun ⟨_, e⟩ => ?_
    rw [levelCoord_fst] at e
    simp [pairLoop, roundLoop, centre, ellipsePoint] at e
    nlinarith [sin_sq_add_cos_sq (2 * π * t), sq_nonneg (cos (2 * π * t) - sin (2 * π * t))]

lemma levelCoord_outer : levelCoord (puncture 0) = (-1, 0) ∧ levelCoord (puncture 2) = (1, 0) := by
  norm_num [levelCoord_puncture]

/-- The rising line is the ellipse around the outer punctures. -/
theorem skein_risingCurve :
    (isPillowMap_pillowMap.curve isPillowPath_risingLine).skein orientation R A =
      diagonalLoop.skein orientation R A := by
  obtain ⟨w₀, w₂, hav⟩ := winds_diagonalLine isPillowPath_risingLine (.inr rfl)
    (fun t => (risingLine_values t).1) (fun t => (risingLine_values t).2.1)
    fun t => (risingLine_values t).2.2
  obtain ⟨l₀, l₂⟩ := levelCoord_outer
  refine (isCutChart_middleChart (.inl rfl) (.inr rfl) l₀ l₂ (sees_levelOffset 0)
    (sees_levelOffset 2)).skein_eq_of_winds (isCutChart_middleChart (.inl rfl) (.inr rfl) l₀ l₂
      (sees_offset 0) (sees_offset 2))
    (fun t => exists_middleChart_eq (.inl rfl) (.inr rfl) l₀ l₂ _ (hav t)) (fun t => ?_) w₀ w₂
    (winds_diagonalLoop (by decide)) (winds_diagonalLoop (by decide))
  refine exists_middleChart_eq (.inl rfl) (.inr rfl) l₀ l₂ (diagonalLoop t)
    (middle_avoid_below (mem_markedPlane.1 (diagonalLoop t).2).1 fun e => ?_)
  simp [diagonalLoop, ellipsePoint] at e ⊢
  nlinarith [sin_sq_add_cos_sq (2 * π * t), sq_nonneg (cos (2 * π * t) - 1 / 5)]

/-- A twisted thin ellipse and a curve with the same windings in the cut from the middle have one
skein. -/
lemma twistHom_skein_thinLoop (v : Fin 2) {k : ℤ} (hk : k = 1 ∨ k = -1) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1)
    (hav : ∀ t, ¬((levelCoord (twistMap v k (thinLoop v.rev t) : ℝ × ℝ)).1 = 0 ∧
      0 ≤ ε * (levelCoord (twistMap v k (thinLoop v.rev t) : ℝ × ℝ)).2))
    {δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane} {f g : ℝ × ℝ → ℂ} (hf : Sees 0 f)
    (hg : Sees 2 g) (hδ : ∀ t, ∃ q ∈ twicePuncturedDisc, middleChart 1 ε q = δ t)
    (hδf : Winds f fun t => (δ t : ℝ × ℝ)) (hδg : Winds g fun t => (δ t : ℝ × ℝ)) :
    twistHom R A v k ((pairLoop v.rev).skein orientation R A) = δ.skein orientation R A := by
  obtain ⟨l₀, l₂⟩ := levelCoord_outer
  obtain ⟨γ, hγ⟩ := SimpleClosedCurve.exists_image (contMDiff_twistMap v k)
    (contMDiff_twistMap v (-k))
    (fun p => by rw [twistMap_twistMap, neg_add_cancel, twistMap_zero, id]) (thinLoop v.rev)
  rw [← skein_thinLoop, twistHom_skein_of_range (δ := γ) (by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext fun t => (hγ t).symm))]
  obtain ⟨i, hi, hi'⟩ : ∃ i, swapped v.rev i ≠ i ∧ swapped v i = 0 := by
    fin_cases v <;> decide
  obtain ⟨j, hj, hj'⟩ : ∃ j, swapped v.rev j ≠ j ∧ swapped v j = 2 := by
    fin_cases v <;> decide
  have wind : ∀ {m : Fin 3}, swapped v.rev m ≠ m →
      Winds (fun p => offset m (planeTwist (centre v) (-k) p)) fun t => (γ t : ℝ × ℝ) := fun hm =>
          by
    have h := winds_thinLoop hm
    have key : ∀ t, planeTwist (centre v) (-k) (γ t : ℝ × ℝ) = thinLoop v.rev t := fun t => by
      rw [hγ t]; exact planeTwist_neg_planeTwist _ _ _
    simp only [Winds, key] at h ⊢
    exact h
  refine (isCutChart_middleChart (.inl rfl) hε l₀ l₂ (hi' ▸ (sees_offset i).comp_twist v hk)
    (hj' ▸ (sees_offset j).comp_twist v hk)).skein_eq_of_winds
      (isCutChart_middleChart (.inl rfl) hε l₀ l₂ hf hg) (fun t => ?_) hδ (wind hi) (wind hj) hδf
          hδg
  refine exists_middleChart_eq (.inl rfl) hε l₀ l₂ (γ t) ?_
  rw [hγ t]
  exact hav t

lemma twistHom_rising (v : Fin 2) {k : ℤ} (hk : k = 1 ∨ k = -1) (hvk : v = 0 ↔ k = 1) :
    twistHom R A v k ((pairLoop v.rev).skein orientation R A) =
      diagonalLoop.skein orientation R A := by
  obtain ⟨l₀, l₂⟩ := levelCoord_outer
  refine twistHom_skein_thinLoop v hk (.inr rfl) (fun t => ?_) (sees_offset 0) (sees_offset 2)
    (fun t => ?_) (winds_diagonalLoop (by decide)) (winds_diagonalLoop (by decide))
  · refine middle_avoid_below (mem_markedPlane.1 (twistMap v k _).2).1 fun e => ?_
    have := twist_thinLoop_cases v hk t e
    rwa [if_pos hvk] at this
  · refine exists_middleChart_eq (.inl rfl) (.inr rfl) l₀ l₂ (diagonalLoop t)
      (middle_avoid_below (mem_markedPlane.1 (diagonalLoop t).2).1 fun e => ?_)
    simp [diagonalLoop, ellipsePoint] at e ⊢
    nlinarith [sin_sq_add_cos_sq (2 * π * t), sq_nonneg (cos (2 * π * t) - 1 / 5)]

lemma twistHom_falling (v : Fin 2) {k : ℤ} (hk : k = 1 ∨ k = -1) (hvk : ¬(v = 0 ↔ k = 1)) :
    twistHom R A v k ((pairLoop v.rev).skein orientation R A) =
      (isPillowMap_pillowMap.curve isPillowPath_fallingLine).skein orientation R A := by
  obtain ⟨w₀, w₂, hav⟩ := winds_diagonalLine isPillowPath_fallingLine (.inl rfl)
    (fun t => (fallingLine_values t).1) (fun t => (fallingLine_values t).2.1)
    fun t => (fallingLine_values t).2.2
  obtain ⟨l₀, l₂⟩ := levelCoord_outer
  refine twistHom_skein_thinLoop v hk (.inl rfl) (fun t => ?_) (sees_levelOffset 0)
    (sees_levelOffset 2)
    (fun t => exists_middleChart_eq (.inl rfl) (.inl rfl) l₀ l₂ _ (hav t)) w₀ w₂
  refine middle_avoid_above (mem_markedPlane.1 (twistMap v k _).2).1 fun e => ?_
  have := twist_thinLoop_cases v hk t e
  rwa [if_neg hvk] at this

/-- The half twists about `(0, -1)` on the loop around `(1, -1)` and `(1, 1)`. -/
theorem twistHom_zero_pairLoop_one :
    twistHom R A 0 1 ((pairLoop 1).skein orientation R A) = diagonalLoop.skein orientation R A ∧
    twistHom R A 0 (-1) ((pairLoop 1).skein orientation R A) =
      (isPillowMap_pillowMap.curve isPillowPath_fallingLine).skein orientation R A :=
  ⟨twistHom_rising 0 (.inl rfl) (by decide), twistHom_falling 0 (.inr rfl) (by decide)⟩

/-- The half twists about `(1, 0)` on the loop around `(-1, -1)` and `(1, -1)`. -/
theorem twistHom_one_pairLoop_zero :
    twistHom R A 1 (-1) ((pairLoop 0).skein orientation R A) = diagonalLoop.skein orientation R A ∧
    twistHom R A 1 1 ((pairLoop 0).skein orientation R A) =
      (isPillowMap_pillowMap.curve isPillowPath_fallingLine).skein orientation R A :=
  ⟨twistHom_rising 1 (.inr rfl) (by decide), twistHom_falling 1 (.inl rfl) (by decide)⟩

/-- The loop around `(π, π)` or `(-π, -π)` is the small loop around the right or left puncture. -/
lemma skein_cornerCurve_outer {i : ℤ} (hi : i = 1 ∨ i = -1) {k l : Fin 3}
    (hk : (k : ℝ) - 1 = i) (hl : (l : ℝ) - 1 = -i) :
    (isPillowMap_pillowMap.cornerCurve hi hi).skein orientation R A =
      (holeLoop k).skein orientation R A := by
  obtain ⟨w, hside⟩ := winds_cornerCurve_first hi k hk
  obtain ⟨w₀, w₂, hav⟩ := winds_diagonalLine isPillowPath_risingLine (.inr rfl)
    (fun t => (risingLine_values t).1) (fun t => (risingLine_values t).2.1)
    fun t => (risingLine_values t).2.2
  have hσ : -(i : ℝ) = 1 ∨ -(i : ℝ) = -1 := by rcases hi with rfl | rfl <;> simp
  have lk : levelCoord (puncture k) = (- -(i : ℝ), 0) := by rw [levelCoord_puncture, hk, neg_neg]
  have ll : levelCoord (puncture l) = (-(i : ℝ), 0) := by rw [levelCoord_puncture, hl]
  have outer : ∀ m : Fin 3, (m : ℝ) - 1 ≠ 0 → Winds (levelOffset m) fun t =>
      (isPillowMap_pillowMap.curve isPillowPath_risingLine t : ℝ × ℝ) := fun m hm => by
    fin_cases m <;> first | exact w₀ | exact w₂ | (norm_num at hm)
  have hi0 : (i : ℝ) ≠ 0 := by rcases hi with rfl | rfl <;> norm_num
  refine (isCutChart_middleChart hσ (.inr rfl) lk ll (sees_levelOffset k) (sees_levelOffset l)
    ).skein_eq_of_winds_left (fun t => ?_) (fun t => ?_)
      (fun t => exists_middleChart_eq hσ (.inr rfl) lk ll _ (hav t))
      (outer k (hk ▸ hi0)) (outer l (hl ▸ neg_ne_zero.2 hi0)) w ?_ (winds_holeLoop k) ?_
  · refine exists_middleChart_eq hσ (.inr rfl) lk ll _ fun ⟨e, _⟩ => ?_
    have := hside t
    rw [e, mul_zero] at this
    exact this.false
  · refine exists_middleChart_eq hσ (.inr rfl) lk ll (holeLoop k t) fun ⟨e, _⟩ => ?_
    have := abs_lt.1 (abs_levelCoord_holeLoop k t)
    rw [e, hk] at this
    rcases hi with rfl | rfl <;> norm_num at this
  · refine not_winds_of_re (sees_levelOffset l) _ (κ := (i : ℝ))
      (by rcases hi with rfl | rfl <;> simp) fun t => ?_
    rw [levelOffset_re, hl]
    nlinarith [hside t, sign_cast hi]
  · refine not_winds_of_re (sees_levelOffset l) _ (κ := (i : ℝ))
      (by rcases hi with rfl | rfl <;> simp) fun t => ?_
    have := abs_lt.1 (abs_levelCoord_holeLoop k t)
    rw [levelOffset_re, hl]
    rw [hk] at this
    rcases hi with rfl | rfl <;> push_cast at this ⊢ <;> nlinarith

/-- The loop around `(π, -π)` is the small loop around `(1, -1)`. -/
lemma skein_cornerCurve_middle :
    (isPillowMap_pillowMap.cornerCurve (i := 1) (j := -1) (.inl rfl) (.inr rfl)).skein
      orientation R A = (holeLoop 1).skein orientation R A := by
  obtain ⟨w, hside⟩ := winds_cornerCurve_middle
  have h2 : levelCoord (puncture 0) = (-1, 0) := by norm_num [levelCoord_puncture]
  refine (isCutChart_sideChart (.inl rfl) h2 (sees_levelOffset 1) (sees_levelOffset 0)
    ).skein_eq_of_winds_left (ε := isPillowMap_pillowMap.axisCurve) (fun t => ?_) (fun t => ?_)
      (fun t => ?_) (winds_axisCurve 1 (by decide)) (winds_axisCurve 0 (by decide)) w ?_
      (winds_holeLoop 1) ?_
  · refine exists_sideChart_eq (.inl rfl) h2 _ fun ⟨_, e⟩ => ?_
    linarith [(abs_lt.1 (hside t)).2]
  · refine exists_sideChart_eq (.inl rfl) h2 (holeLoop 1 t) fun ⟨_, e⟩ => ?_
    have := (abs_lt.1 (abs_levelCoord_holeLoop 1 t)).2
    norm_num at this
    linarith
  · refine exists_sideChart_eq (.inl rfl) h2 _ fun ⟨e₁, e₂⟩ => ?_
    have e := (curve_level_snd isPillowPath_axisLine t).1 e₁
    rw [pillow_curve_level, one_mul] at e₂
    obtain ⟨-, -, -, b₄, -, b₆⟩ := line_bounds
    obtain ⟨x, rfl | rfl, -, hs⟩ := axisLine_zero e <;> rw [hs] at e₂ <;> linarith
  · refine not_winds_of_re (sees_levelOffset 0) _ (κ := 1) (.inl rfl) fun t => ?_
    rw [levelOffset_re]
    norm_num
    linarith [(abs_lt.1 (hside t)).1]
  · refine not_winds_of_re (sees_levelOffset 0) _ (κ := 1) (.inl rfl) fun t => ?_
    have := (abs_lt.1 (abs_levelCoord_holeLoop 1 t)).1
    rw [levelOffset_re]
    norm_num at this ⊢
    linarith

/-- The loop around `(-π, π)` is the loop around all three punctures. -/
lemma skein_cornerCurve_edge :
    (isPillowMap_pillowMap.cornerCurve (i := -1) (j := 1) (.inr rfl) (.inl rfl)).skein
      orientation R A = outerLoop.skein orientation R A := by
  obtain ⟨w, w', hmem⟩ := winds_cornerCurve_edge
  obtain ⟨v, v', vmem⟩ := winds_outerLoop
  refine isCutChart_outerChart.skein_eq_of_winds_left (ε := isPillowMap_pillowMap.crossCurve)
    hmem vmem (fun t => ?_) (winds_crossCurve_edge 0 (.inl rfl))
        (winds_crossCurve_edge 1 (.inr rfl))
    w w' v v'
  refine exists_outerChart_eq _ fun ⟨e₁, e₂, e₃⟩ => ?_
  have e := (curve_level_snd isPillowPath_crossLine t).1 e₁
  rw [pillow_curve_level] at e₂ e₃
  obtain ⟨b₁, b₂, -⟩ := line_bounds
  obtain ⟨y, rfl | rfl, -, hs⟩ := crossLine_zero e <;> rw [hs] at e₂ e₃ <;> linarith

end Canon.Skein.FourPuncturedSphere

end
