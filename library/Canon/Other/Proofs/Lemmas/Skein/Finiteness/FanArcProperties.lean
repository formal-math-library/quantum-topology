import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.FanArc

/-!
# Properties of the arcs over a pillow

The point of an arc is smooth in the time, the framing is independent of the velocity, and the
shadow of a point over a leg determines the offset of the leg and the depth.
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace Canon.Skein

/-- The weight lies in the unit interval and is constant off `(1/8, 3/16)`. -/
theorem legWeight_spec (ρ : ℝ) : legWeight ρ ∈ Icc (0 : ℝ) 1 ∧ (ρ ≤ 1 / 8 → legWeight ρ = 0) ∧
    (3 / 16 ≤ ρ → legWeight ρ = 1) :=
  ⟨⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    fun h => smoothTransition.zero_of_nonpos (by linarith),
    fun h => smoothTransition.one_of_one_le (by linarith)⟩

/-- The parallel share lies in the unit interval and is constant off `(1/2, 3/4)`. -/
theorem legLevel_spec (ρ : ℝ) : legLevel ρ ∈ Icc (0 : ℝ) 1 ∧ (ρ ≤ 1 / 2 → legLevel ρ = 0) ∧
    (3 / 4 ≤ ρ → legLevel ρ = 1) :=
  ⟨⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    fun h => smoothTransition.zero_of_nonpos (by linarith),
    fun h => smoothTransition.one_of_one_le (by linarith)⟩

/-- The horizontal share of the framing lies in the unit interval and is constant off `(1, 2)`. -/
theorem framingShare_spec (ρ : ℝ) : framingShare ρ ∈ Icc (0 : ℝ) 1 ∧
    (ρ ≤ 1 → framingShare ρ = 0) ∧ (2 ≤ ρ → framingShare ρ = 1) :=
  ⟨⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    fun h => smoothTransition.zero_of_nonpos (by linarith),
    fun h => smoothTransition.one_of_one_le (by linarith)⟩

/-- The spread is twice the depth near the centre, one far out, and between zero and `3/2` at
positive depths. -/
theorem legSpread_spec {ρ : ℝ} (hρ : 0 < ρ) :
    legSpread ρ ∈ Ioc (0 : ℝ) (3 / 2) ∧ (ρ ≤ 1 / 2 → legSpread ρ = 2 * ρ) ∧
      (3 / 4 ≤ ρ → legSpread ρ = 1) := by
  obtain ⟨⟨h0, h1⟩, hlo, hhi⟩ := legLevel_spec ρ
  refine ⟨⟨?_, ?_⟩, fun h =>
      by rw [legSpread, hlo h]; ring, fun h => by rw [legSpread, hhi h]; ring⟩
  · rcases lt_or_ge (legLevel ρ) 1 with h | h
    · unfold legSpread; nlinarith
    · rw [legSpread, le_antisymm h1 h]; norm_num
  · rcases le_or_gt ρ (3 / 4) with h | h
    · unfold legSpread; nlinarith
    · rw [legSpread, hhi h.le]; norm_num

/-- The inner weight of an arc: zero near the ends, one in the middle and symmetric. -/
theorem arcTurn_spec (t : ℝ) : arcTurn t ∈ Icc (0 : ℝ) 1 ∧
    (t ≤ 1 / 3 ∨ 2 / 3 ≤ t → arcTurn t = 0) ∧ (4 / 9 ≤ t → t ≤ 5 / 9 → arcTurn t = 1) ∧
    arcTurn (1 - t) = arcTurn t := by
  refine ⟨⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)⟩, fun h => ?_, fun h h' => ?_, ?_⟩
  · rcases h with h | h
    · rw [arcTurn, smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · rw [arcTurn, smoothTransition.zero_of_nonpos (x := 9 * (1 - t) - 3) (by linarith), mul_zero]
  · rw [arcTurn, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith), one_mul]
  · rw [arcTurn, arcTurn, sub_sub_cancel, mul_comm]

/-- The share of the turn: zero until `9/20`, one from `11/20`. -/
theorem arcShare_spec (t : ℝ) : arcShare t ∈ Icc (0 : ℝ) 1 ∧ (t ≤ 9 / 20 → arcShare t = 0) ∧
    (11 / 20 ≤ t → arcShare t = 1) ∧ arcShare (1 - t) = 1 - arcShare t := by
  refine ⟨⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    fun h => smoothTransition.zero_of_nonpos (by linarith),
    fun h => smoothTransition.one_of_one_le (by linarith), ?_⟩
  have h := smoothTransition.pos_denom (10 * t - 9 / 2)
  rw [arcShare, arcShare, smoothTransition, smoothTransition,
    show 10 * (1 - t) - 9 / 2 = 1 - (10 * t - 9 / 2) by ring, sub_sub_cancel,
    add_comm (expNegInvGlue (1 - (10 * t - 9 / 2))), eq_sub_iff_add_eq, ← add_div,
    add_comm (expNegInvGlue (1 - (10 * t - 9 / 2))), div_self h.ne']

/-- The hypotheses on the depth interval of an arc. -/
structure IsArcInterval (D ε : ℝ) : Prop where
  pos : 0 < D
  gap_pos : 0 < ε
  le : D + ε ≤ 1 / 8

variable {D ε : ℝ}

/-- The depth of an arc is symmetric, stays above its interval, is affine near the ends and lies
in the interval in the middle. -/
theorem arcDepth_spec (h : IsArcInterval D ε) {t : ℝ} (h₀ : -(1 / 2) ≤ t) (h₁ : t ≤ 3 / 2) :
    arcDepth D ε (1 - t) = arcDepth D ε t ∧ D ≤ arcDepth D ε t ∧ arcDepth D ε t ≤ 11 / 4 ∧
      (t ≤ 1 / 3 → arcDepth D ε t = 5 / 2 - t / 2) ∧
      (4 / 9 ≤ t → t ≤ 5 / 9 → arcDepth D ε t ≤ D + ε) := by
  obtain ⟨⟨hT0, hT1⟩, hz, ho, hs⟩ := arcTurn_spec t
  have hm : min t (1 - t) ≤ 1 / 2 ∧ -(1 / 2) ≤ min t (1 - t) :=
    ⟨min_le_iff.2 ((le_total t (1 / 2)).imp_right fun h => by linarith),
      le_min h₀ (by linarith)⟩
  have hL : D ≤ 5 / 2 - min t (1 - t) / 2 := by linarith [h.le, h.gap_pos]
  have hV : 0 ≤ ε * (9 * (2 * t - 1) ^ 2) := by have := h.gap_pos; positivity
  refine ⟨?_, ?_, ?_, fun ht => ?_, fun ht ht' => ?_⟩
  · rw [arcDepth, arcDepth, hs, sub_sub_cancel, min_comm,
      show (2 * (1 - t) - 1) ^ 2 = (2 * t - 1) ^ 2 by ring]
  · unfold arcDepth; nlinarith
  · rcases eq_or_ne (arcTurn t) 0 with h0 | h0
    · rw [arcDepth, h0]; linarith
    · have ht : 1 / 3 < t ∧ t < 2 / 3 := by
        constructor <;> by_contra hh <;> push Not at hh
        · exact h0 (hz (.inl hh))
        · exact h0 (hz (.inr hh))
      have : ε * (9 * (2 * t - 1) ^ 2) ≤ ε * 1 :=
        mul_le_mul_of_nonneg_left (by nlinarith) h.gap_pos.le
      unfold arcDepth
      nlinarith [h.le]
  · rw [arcDepth, hz (.inl ht), min_eq_left (by linarith)]
    ring
  · rw [arcDepth, ho ht ht']
    have : ε * (9 * (2 * t - 1) ^ 2) ≤ ε * 1 :=
      mul_le_mul_of_nonneg_left (by nlinarith) h.gap_pos.le
    linarith

/-- The depth of an arc goes down until the middle and up afterwards. -/
theorem exists_hasDerivAt_arcDepth (h : IsArcInterval D ε) {t : ℝ} (ht : t < 1 / 2) : ∃ d < 0,
    HasDerivAt (arcDepth D ε) d t := by
  set T' := deriv arcTurn t
  have hTd : HasDerivAt arcTurn T' t :=
    (((smoothTransition.contDiff (n := 1)).comp (by fun_prop)).mul
      ((smoothTransition.contDiff (n := 1)).comp (by fun_prop))).differentiable (by simp) t
      |>.hasDerivAt
  have hT' : 0 ≤ T' := by
    have hev : arcTurn =ᶠ[𝓝 t] fun u => smoothTransition (9 * u - 3) := by
      filter_upwards [Iio_mem_nhds (show t < 5 / 9 by linarith)] with u hu
      rw [arcTurn, smoothTransition.one_of_one_le (x := 9 * (1 - u) - 3)
        (by linarith [mem_Iio.1 hu]), mul_one]
    show 0 ≤ deriv arcTurn t
    rw [hev.deriv_eq]
    exact Monotone.deriv_nonneg fun u v huv => smoothTransition.monotone (by linarith)
  have hd := (((hTd.const_sub 1).mul (((hasDerivAt_id' t).div_const 2).const_sub (5 / 2))).add
    (hTd.mul (((((hasDerivAt_id' t).const_mul 2).sub_const 1).pow 2).const_mul
      9 |>.const_mul ε |>.const_add D)))
  refine ⟨_, ?_, hd.congr_of_eventuallyEq ?_⟩
  · obtain ⟨⟨hT0, hT1⟩, hz, -, -⟩ := arcTurn_spec t
    rcases eq_or_ne (arcTurn t) 0 with h0 | h0
    · have : T' = 0 := by
        refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun u => ?_)
        rw [h0]
        exact (arcTurn_spec u).1.1
      rw [h0, this]
      norm_num
    · have ht3 : 1 / 3 < t := by
        by_contra hh
        exact h0 (hz (.inl (not_lt.1 hh)))
      have hV : ε * (9 * (2 * t - 1) ^ 2) ≤ ε * 1 :=
        mul_le_mul_of_nonneg_left (by nlinarith) h.gap_pos.le
      have h1 : T' * (D + ε * (9 * (2 * t - 1) ^ 2) - (5 / 2 - t / 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hT' (by linarith [h.le])
      have h2 : arcTurn t * ε * (2 * t - 1) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (hT0.lt_of_ne' h0) h.gap_pos) (by linarith)
      norm_num
      nlinarith
  · filter_upwards [Iio_mem_nhds ht] with u hu
    simp only [arcDepth, min_eq_left (show u ≤ 1 - u by linarith [mem_Iio.1 hu]), Pi.add_apply,
      Pi.mul_apply, Pi.pow_apply]

/-- The depth of an arc decreases strictly in the first half of the time. -/
theorem strictAntiOn_arcDepth (h : IsArcInterval D ε) :
    StrictAntiOn (arcDepth D ε) (Icc 0 (1 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x hx => ?_) fun x hx => ?_
  · exact ((by unfold arcDepth arcTurn; fun_prop :
      Continuous (arcDepth D ε))).continuousWithinAt
  · rw [interior_Icc] at hx
    obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_arcDepth h hx.2
    exact hd.deriv ▸ hd0

/-- On the unit interval an arc is deepest at its ends only. -/
theorem arcDepth_le_start (h : IsArcInterval D ε) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < 1) :
    arcDepth D ε t ≤ 5 / 2 ∧ (arcDepth D ε t = 5 / 2 → t = 0) := by
  have h0 : arcDepth D ε 0 = 5 / 2 := by
    rw [(arcDepth_spec h (t := 0) (by norm_num) (by norm_num)).2.2.2.1 (by norm_num)]
    norm_num
  have key : ∀ u, 0 < u → u ≤ 1 / 2 → arcDepth D ε u < 5 / 2 := fun u hu hu' =>
    h0 ▸ strictAntiOn_arcDepth h ⟨le_rfl, by norm_num⟩ ⟨hu.le, hu'⟩ hu
  have hlt : 0 < t → arcDepth D ε t < 5 / 2 := fun ht => by
    rcases le_total t (1 / 2) with h2 | h2
    · exact key t ht h2
    · rw [← (arcDepth_spec h (t := t) (by linarith) (by linarith)).1]
      exact key _ (by linarith) (by linarith)
  rcases h₀.lt_or_eq with ht | rfl
  · exact ⟨(hlt ht).le, fun e => absurd e (hlt ht).ne⟩
  · exact ⟨h0.le, fun _ => rfl⟩

/-- The coordinates, in the frame of a leg, of its point at a depth. -/
theorem coord_fanPoint_legAngle (P : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ μ, μ = legWeight ρ + (1 - legWeight ρ) / √(1 + (2 * P.2) ^ 2) ∧ 0 < μ ∧ μ ≤ 1 ∧
      axialCoord P.1 (fanPoint P ρ (legAngle P)) = ρ * μ ∧
      lateralCoord P.1 (fanPoint P ρ (legAngle P)) = P.2 * legSpread ρ * μ ∧
      fanPoint P ρ (legAngle P) 2 = 0 := by
  obtain ⟨⟨h0, h1⟩, hlo, hhi⟩ := legWeight_spec ρ
  set s := √(1 + (2 * P.2) ^ 2) with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (2 * P.2)])
  have hdiv : (1 - legWeight ρ) / s ≤ 1 - legWeight ρ :=
    div_le_self (by linarith) hs1
  refine ⟨_, rfl, ?_, by linarith, ?_, ?_, ?_⟩
  · rcases h1.lt_or_eq with h | h
    · have := div_pos (sub_pos.2 h) (zero_lt_one.trans_le hs1)
      linarith
    · rw [h]; simp
  · simp [fanPoint, legAngle, axialCoord_apply, radialVector, Real.cos_add, Real.sin_add,
      Real.cos_arctan, Real.sin_arctan, ← hs]
    field_simp
    linear_combination (ρ * (legWeight ρ * s + 1 - legWeight ρ)) *
      Real.sin_sq_add_cos_sq P.1
  · have hsp : (1 - legWeight ρ) * (2 * ρ) = (1 - legWeight ρ) * legSpread ρ := by
      rcases le_or_gt ρ (1 / 2) with h | h
      · rw [(legSpread_spec hρ).2.1 h]
      · rw [hhi (by linarith), sub_self, zero_mul, zero_mul]
    simp [fanPoint, legAngle, lateralCoord_apply, radialVector, Real.cos_add, Real.sin_add,
      Real.cos_arctan, Real.sin_arctan, ← hs]
    field_simp
    linear_combination
      (P.2 * ((1 - legWeight ρ) * (2 * ρ) + legWeight ρ * legSpread ρ * s)) *
        Real.sin_sq_add_cos_sq P.1 + P.2 * hsp
  · simp [fanPoint, radialVector]

/-- Near the centre the fan point lies on its polar ray. -/
theorem fanPoint_of_le (P : ℝ × ℝ) {ρ : ℝ} (θ : ℝ) (h : ρ ≤ 1 / 8) :
    fanPoint P ρ θ = ρ • radialVector θ := by
  simp [fanPoint, (legWeight_spec ρ).2.1 h]

/-- The fan lines have slope twice the offset. -/
theorem radialVector_legAngle (P : ℝ × ℝ) :
    √(1 + (2 * P.2) ^ 2) • radialVector (legAngle P) =
      radialVector P.1 + (2 * P.2) • radialVector (P.1 + π / 2) := by
  have hs : √(1 + (2 * P.2) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  ext i
  fin_cases i <;>
    simp [legAngle, radialVector, Real.cos_add, Real.sin_add, Real.cos_arctan,
      Real.sin_arctan] <;>
    field_simp
  all_goals ring

/-- A point over a leg determines the offset and the depth: equal coordinates along and across the
ray give equal offsets and depths. -/
theorem eq_of_coord_fanPoint {α τ τ' ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hA : axialCoord α (fanPoint (α, τ) ρ (legAngle (α, τ))) =
      axialCoord α (fanPoint (α, τ') ρ' (legAngle (α, τ'))))
    (hL : lateralCoord α (fanPoint (α, τ) ρ (legAngle (α, τ))) =
      lateralCoord α (fanPoint (α, τ') ρ' (legAngle (α, τ')))) : τ = τ' ∧ ρ = ρ' := by
  obtain ⟨μ, hμ, hμ0, hμ1, hA₁, hL₁, -⟩ := coord_fanPoint_legAngle (α, τ) ρ hρ
  obtain ⟨μ', hμ', hμ0', hμ1', hA₂, hL₂, -⟩ := coord_fanPoint_legAngle (α, τ') ρ' hρ'
  rw [hA₁, hA₂] at hA
  rw [hL₁, hL₂] at hL
  dsimp only at hμ hμ' hL
  rcases le_or_gt ρ (1 / 2) with hs | hs <;> rcases le_or_gt ρ' (1 / 2) with hs' | hs'
  · rw [(legSpread_spec hρ).2.1 hs, (legSpread_spec hρ').2.1 hs'] at hL
    obtain rfl : τ = τ' := mul_right_cancel₀ (b := ρ * μ) (by positivity)
      (by linear_combination hL / 2 - τ' * hA)
    refine ⟨rfl, ?_⟩
    set k := √(1 + (2 * τ) ^ 2) with hk
    have hk1 : 0 ≤ 1 - 1 / k := by
      rw [sub_nonneg, div_le_one (Real.sqrt_pos.2 (by positivity))]
      exact Real.one_le_sqrt.2 (by nlinarith)
    have mono : ∀ a b, 0 < a → a < b → a * (legWeight a + (1 - legWeight a) / k) <
        b * (legWeight b + (1 - legWeight b) / k) := fun a b ha hab => by
      have hw : legWeight a ≤ legWeight b := smoothTransition.monotone (by linarith)
      have h0 : 0 < legWeight b + (1 - legWeight b) / k := by
        have := div_pos one_pos (show 0 < k from Real.sqrt_pos.2 (by positivity))
        rw [sub_div]
        linarith [mul_nonneg (legWeight_spec b).1.1 hk1,
          show legWeight b / k = legWeight b * (1 / k) by ring]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ ha.le)
        (mul_lt_mul_of_pos_right hab h0)
      have := mul_le_mul_of_nonneg_right hw hk1
      rw [sub_div, sub_div]
      linarith [show legWeight a / k = legWeight a * (1 / k) by ring,
        show legWeight b / k = legWeight b * (1 / k) by ring]
    rw [hμ, hμ'] at hA
    rcases lt_trichotomy ρ ρ' with h | h | h
    · exact absurd hA (mono _ _ hρ h).ne
    · exact h
    · exact absurd hA.symm (mono _ _ hρ' h).ne
  · rw [hμ', (legWeight_spec ρ').2.2 (by linarith)] at hA
    simp at hA
    nlinarith
  · rw [hμ, (legWeight_spec ρ).2.2 (by linarith)] at hA
    simp at hA
    nlinarith
  · rw [hμ, hμ', (legWeight_spec ρ).2.2 (by linarith), (legWeight_spec ρ').2.2 (by linarith)]
      at hA
    rw [hμ, hμ', (legWeight_spec ρ).2.2 (by linarith), (legWeight_spec ρ').2.2 (by linarith)]
      at hL
    simp at hA hL
    subst hA
    exact ⟨mul_right_cancel₀ (legSpread_spec hρ).1.1.ne' hL, rfl⟩

variable {c ν r : ℝ} {P Q : ℝ × ℝ}

/-- Reversing the time exchanges the legs. -/
theorem pillowArc_symm (h : IsArcInterval D ε) {t : ℝ} (h₀ : -(1 / 2) ≤ t) (h₁ : t ≤ 3 / 2) :
    pillowArc c ν r Q P D ε (1 - t) = pillowArc c ν r P Q D ε t ∧
      pillowArcFraming ν Q P D ε (1 - t) = pillowArcFraming ν P Q D ε t := by
  obtain ⟨hs, -, -, -, hmid⟩ := arcDepth_spec h h₀ h₁
  have hshare := (arcShare_spec t).2.2.2
  rcases eq_or_ne t (1 / 2) with rfl | hne
  · have hd := (hmid (by norm_num) (by norm_num)).trans h.le
    norm_num at hshare
    simp only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, pillowArc, pillowArcFraming, fanArc,
      fanPoint_of_le _ _ hd, pillowHeight, pillowHalfHeight, legFraming,
      (legLevel_spec _).2.1 (hd.trans (by norm_num)),
      (framingShare_spec _).2.1 (hd.trans (by norm_num))]
    have : arcShare (1 / 2) = 1 / 2 := by linarith
    refine ⟨?_, by simp⟩
    rw [this, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, add_comm (1 / 2 * legAngle Q)]
    simp
  · have hl : arcLeg Q P (1 - t) = arcLeg P Q t := by
      rcases lt_or_gt_of_ne hne with h' | h'
      · rw [arcLeg, arcLeg, if_neg (by linarith), if_pos h'.le]
      · rw [arcLeg, arcLeg, if_pos (by linarith), if_neg (by linarith)]
    simp only [pillowArc, pillowArcFraming, fanArc, hl, hs, hshare, sub_sub_cancel]
    exact ⟨by rw [add_comm (arcShare t * legAngle Q)], trivial⟩

/-- Before the turn an arc runs over its first leg. -/
theorem pillowArc_eq_of_le {t : ℝ} (ht : t ≤ 9 / 20) :
    pillowArc c ν r P Q D ε t = fanPoint P (arcDepth D ε t) (legAngle P) +
        pillowHeight c ν r P.2 (arcDepth D ε t) • !₂[0, 0, 1] ∧
      pillowArcFraming ν P Q D ε t = legFraming ν P (arcDepth D ε t) := by
  have hl : arcLeg P Q t = P := if_pos (by linarith)
  simp [pillowArc, pillowArcFraming, fanArc, hl, (arcShare_spec t).2.1 ht]

/-- In the middle an arc runs over polar angles near the centre at the full thickness. -/
theorem pillowArc_eq_of_mid (h : IsArcInterval D ε) {t : ℝ} (h₀ : 4 / 9 ≤ t) (h₁ : t ≤ 5 / 9) :
    pillowArc c ν r P Q D ε t = arcDepth D ε t •
          radialVector ((1 - arcShare t) * legAngle P + arcShare t * legAngle Q) +
        (r * (c / 2 + ν * (c / 2))) • !₂[0, 0, 1] ∧
      pillowArcFraming ν P Q D ε t = ν • !₂[0, 0, 1] := by
  have hd := ((arcDepth_spec h (by linarith) (by linarith)).2.2.2.2 h₀ h₁).trans h.le
  simp [pillowArc, pillowArcFraming, fanArc, fanPoint_of_le _ _ hd, pillowHeight, pillowHalfHeight,
    legFraming, (legLevel_spec _).2.1 (hd.trans (by norm_num)),
    (framingShare_spec _).2.1 (hd.trans (by norm_num))]

/-- Near its start an arc is straight, parallel to the ray and framed outwards. -/
theorem pillowArc_eq_of_start (h : IsArcInterval D ε) {t : ℝ} (h₀ : -(1 / 2) ≤ t)
    (h₁ : t ≤ 1 / 3) :
    pillowArc c ν r P Q D ε t = (5 / 2 - t / 2) • radialVector P.1 +
          P.2 • radialVector (P.1 + π / 2) + pillowHeight c ν r P.2 1 • !₂[0, 0, 1] ∧
      pillowArcFraming ν P Q D ε t = Real.sign P.2 • radialVector (P.1 + π / 2) := by
  obtain ⟨e₁, e₂⟩ := pillowArc_eq_of_le (c := c) (ν := ν) (r := r) (P := P) (Q := Q) (D := D)
    (ε := ε) (t := t) (by linarith)
  rw [e₁, e₂, (arcDepth_spec h h₀ (by linarith)).2.2.2.1 h₁]
  simp [fanPoint, pillowHeight, pillowHalfHeight, legFraming,
    (legWeight_spec (5 / 2 - t / 2)).2.2 (by linarith),
    (legLevel_spec (5 / 2 - t / 2)).2.2 (by linarith), (legLevel_spec 1).2.2 (by norm_num),
    (framingShare_spec (5 / 2 - t / 2)).2.2 (by linarith),
    (legSpread_spec (show (0 : ℝ) < 5 / 2 - t / 2 by linarith)).2.2 (by linarith)]

/-- The square root in the height of a thin leg is of a positive number. -/
theorem radicand_pos (hc : 0 < c) {τ : ℝ} (hτ : |τ| < c) (ρ : ℝ) :
    0 < 1 - (legLevel ρ * τ / c) ^ 2 := by
  have h : |legLevel ρ * τ / c| < 1 := by
    rw [abs_div, abs_mul, abs_of_pos hc, div_lt_one hc, abs_of_nonneg (legLevel_spec ρ).1.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (legLevel_spec ρ).1.2).trans_lt hτ
  have := (sq_lt_one_iff_abs_lt_one _).2 h
  linarith

/-- Thin arcs are smooth. -/
theorem contDiffOn_pillowArc (h : IsArcInterval D ε) (hc : 0 < c) (hP : |P.2| < c)
    (hQ : |Q.2| < c) :
    ContDiffOn ℝ ∞ (pillowArc c ν r P Q D ε) (Ioo (-(1 / 2)) (3 / 2)) ∧
      ContDiffOn ℝ ∞ (pillowArcFraming ν P Q D ε) (Ioo (-(1 / 2)) (3 / 2)) := by
  have hS : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hrad : ContDiff ℝ ∞ radialVector :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp [radialVector] <;> fun_prop
  suffices key : ∀ t ∈ Ioo (-(1 / 2) : ℝ) (3 / 2),
      ContDiffAt ℝ ∞ (pillowArc c ν r P Q D ε) t ∧
        ContDiffAt ℝ ∞ (pillowArcFraming ν P Q D ε) t from
    ⟨fun t ht => (key t ht).1.contDiffWithinAt, fun t ht => (key t ht).2.contDiffWithinAt⟩
  intro t ht
  have hθ : ContDiff ℝ ∞ fun u => (1 - arcShare u) * legAngle P + arcShare u * legAngle Q := by
    unfold arcShare
    fun_prop
  have hdep : ∀ u, u ≠ 1 / 2 → ContDiffAt ℝ ∞ (arcDepth D ε) u := fun u hu => by
    rcases lt_or_gt_of_ne hu with hu | hu
    · refine ContDiffAt.congr_of_eventuallyEq (f := fun v => (1 - arcTurn v) * (5 / 2 - v / 2) +
        arcTurn v * (D + ε * (9 * (2 * v - 1) ^ 2))) ?_ ?_
      · unfold arcTurn; fun_prop
      · filter_upwards [Iio_mem_nhds hu] with v hv
        rw [arcDepth, min_eq_left (by linarith [mem_Iio.1 hv])]
    · refine ContDiffAt.congr_of_eventuallyEq (f := fun v => (1 - arcTurn v) *
        (5 / 2 - (1 - v) / 2) + arcTurn v * (D + ε * (9 * (2 * v - 1) ^ 2))) ?_ ?_
      · unfold arcTurn; fun_prop
      · filter_upwards [Ioi_mem_nhds hu] with v hv
        rw [arcDepth, min_eq_right (by linarith [mem_Ioi.1 hv])]
  rcases eq_or_ne t (1 / 2) with rfl | hne
  · have hev := Ioo_mem_nhds (show (4 / 9 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 5 / 9 by norm_num)
    constructor
    · refine ContDiffAt.congr_of_eventuallyEq (f := fun u => (D + ε * (9 * (2 * u - 1) ^ 2)) •
          radialVector ((1 - arcShare u) * legAngle P + arcShare u * legAngle Q) +
          (r * (c / 2 + ν * (c / 2))) • !₂[0, 0, 1]) ?_ ?_
      · exact ((by fun_prop : ContDiff ℝ ∞ fun u : ℝ => D + ε * (9 * (2 * u - 1) ^ 2)).smul
          (hrad.comp hθ)).contDiffAt.add contDiffAt_const
      · filter_upwards [hev] with u hu
        rw [(pillowArc_eq_of_mid h hu.1.le hu.2.le).1, arcDepth,
          (arcTurn_spec u).2.2.1 hu.1.le hu.2.le]
        simp
    · refine (contDiffAt_const (c := ν • !₂[(0 : ℝ), 0, 1])).congr_of_eventuallyEq ?_
      filter_upwards [hev] with u hu
      exact (pillowArc_eq_of_mid (c := c) (r := r) h hu.1.le hu.2.le).2
  obtain ⟨L, hL, hev⟩ : ∃ L : ℝ × ℝ, |L.2| < c ∧ ∀ᶠ u in 𝓝 t, arcLeg P Q u = L := by
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨P, hP, (gt_mem_nhds h').mono fun u hu => if_pos hu.le⟩
    · exact ⟨Q, hQ, (lt_mem_nhds h').mono fun u hu => if_neg hu.not_ge⟩
  have hd := hdep t hne
  constructor
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun u => fanPoint L (arcDepth D ε u)
        ((1 - arcShare u) * legAngle P + arcShare u * legAngle Q) +
        pillowHeight c ν r L.2 (arcDepth D ε u) • !₂[0, 0, 1]) ?_
      (hev.mono fun u hu => by simp [pillowArc, fanArc, hu])
    have hw : ContDiff ℝ ∞ legWeight := by unfold legWeight; fun_prop
    have hl : ContDiff ℝ ∞ legLevel := by unfold legLevel; fun_prop
    have hp : ContDiff ℝ ∞ legSpread := by unfold legSpread; fun_prop
    refine (ContDiffAt.add (ContDiffAt.add ?_ ?_) ?_).add ?_
    · exact (((contDiffAt_const.sub (hw.contDiffAt.comp t hd)).mul hd)).smul
        (hrad.comp hθ).contDiffAt
    · exact (((hw.contDiffAt.comp t hd).mul hd)).smul contDiffAt_const
    · exact ((hw.contDiffAt.comp t hd).mul
        (contDiffAt_const.mul (hp.contDiffAt.comp t hd))).smul contDiffAt_const
    · have hlt : ContDiffAt ℝ ∞ (fun u => legLevel (arcDepth D ε u)) t := hl.contDiffAt.comp t hd
      have hs : ContDiffAt ℝ ∞ (fun u => pillowHeight c ν r L.2 (arcDepth D ε u)) t :=
        contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.mul
          (contDiffAt_const.mul (ContDiffAt.sqrt (contDiffAt_const.sub
            (((hlt.mul contDiffAt_const).div_const c).pow 2))
              (radicand_pos hc hL _).ne'))))
      exact hs.smul contDiffAt_const
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun u => legFraming ν L (arcDepth D ε u)) ?_
      (hev.mono fun u hu => by simp [pillowArcFraming, hu])
    have hf : ContDiff ℝ ∞ framingShare := by unfold framingShare; fun_prop
    exact (((contDiffAt_const.sub (hf.contDiffAt.comp t hd)).mul contDiffAt_const).smul
      contDiffAt_const).add (((hf.contDiffAt.comp t hd).mul contDiffAt_const).smul contDiffAt_const)

/-- A vector on which a functional does not vanish is independent of a non-zero vector it kills. -/
theorem linearIndependent_of_functional {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V →ₗ[ℝ] ℝ)
    {v w : V} (hv : f v ≠ 0) (hw : f w = 0) (hw0 : w ≠ 0) : LinearIndependent ℝ ![v, w] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have ha : a = 0 := by
    have := congrArg f h
    simp [hw, hv] at this
    exact this
  subst ha
  simpa [hw0] using h

/-- The polar frame: the coordinates of the unit vectors of a direction in its own frame. -/
theorem coord_radialVector (θ : ℝ) : axialCoord θ (radialVector θ) = 1 ∧
    lateralCoord θ (radialVector θ) = 0 ∧ radialVector θ 2 = 0 := by
  simp [axialCoord_apply, lateralCoord_apply, radialVector]
  constructor
  · linear_combination Real.sin_sq_add_cos_sq θ
  · ring

/-- The polar direction turns towards the one a right angle further. -/
theorem hasDerivAt_radialVector (θ : ℝ) :
    HasDerivAt radialVector (radialVector (θ + π / 2)) θ := by
  have e : radialVector = fun u : ℝ =>
      Real.cos u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        Real.sin u • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    funext u
    ext i
    fin_cases i <;> simp [radialVector]
  rw [e]
  exact (((Real.hasDerivAt_cos θ).smul_const _).add
    ((Real.hasDerivAt_sin θ).smul_const _)).congr_deriv
    (by simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two])

/-- The framing of an arc is independent of its velocity in the first half. -/
theorem linearIndependent_pillowArc_of_le (h : IsArcInterval D ε) (hc : 0 < c) (hP : |P.2| < c)
    (hQ : |Q.2| < c) (hP0 : P.2 ≠ 0) (hν : ν ≠ 0) (hne : legAngle P ≠ legAngle Q) {t : ℝ}
    (h₀ : -(1 / 2) < t) (h₁ : t ≤ 1 / 2) :
    LinearIndependent ℝ
      ![deriv (pillowArc c ν r P Q D ε) t, pillowArcFraming ν P Q D ε t] := by
  have hd : DifferentiableAt ℝ (pillowArc c ν r P Q D ε) t :=
    ((contDiffOn_pillowArc h hc hP hQ).1.contDiffAt
      (Ioo_mem_nhds h₀ (by linarith))).differentiableAt (by simp)
  have hderiv : ∀ f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      f (deriv (pillowArc c ν r P Q D ε) t) = deriv (fun u => f (pillowArc c ν r P Q D ε u)) t :=
    fun f => (f.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv.symm
  rcases lt_or_ge t (9 / 20) with ht | ht
  · obtain ⟨d, hd0, hρ⟩ := exists_hasDerivAt_arcDepth h (t := t) (by linarith)
    obtain ⟨hDle, -⟩ := (arcDepth_spec h h₀.le (by linarith : t ≤ 3 / 2)).2
    set k := √(1 + (2 * P.2) ^ 2)
    set e : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    have hk : 1 ≤ k := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (2 * P.2)])
    have he : axialCoord P.1 e = 0 ∧ axialCoord P.1 (radialVector (P.1 + π / 2)) = 0 :=
      ⟨by simp [e, axialCoord_apply], (coord_radialVector_add P.1).2.1⟩
    refine linearIndependent_of_functional (axialCoord P.1).toLinearMap ?_ ?_ ?_
    · show axialCoord P.1 _ ≠ 0
      rw [hderiv]
      have hev : (fun u => axialCoord P.1 (pillowArc c ν r P Q D ε u)) =ᶠ[𝓝 t] fun u =>
          arcDepth D ε u * (legWeight (arcDepth D ε u) + (1 - legWeight (arcDepth D ε u)) / k) := by
        filter_upwards [Iio_mem_nhds ht, Ioi_mem_nhds h₀] with u hu hu'
        obtain ⟨-, hDu, -⟩ := arcDepth_spec h (mem_Ioi.1 hu').le
          (by linarith [mem_Iio.1 hu] : u ≤ 3 / 2)
        obtain ⟨μ, hμ, -, -, hA, -⟩ :=
          coord_fanPoint_legAngle P (arcDepth D ε u) (h.pos.trans_le hDu)
        rw [(pillowArc_eq_of_le (mem_Iio.1 hu).le).1, map_add, map_smul, he.1, smul_zero, add_zero,
          hA, hμ]
      have hw : HasDerivAt legWeight (deriv legWeight (arcDepth D ε t)) (arcDepth D ε t) :=
        (((smoothTransition.contDiff (n := 1)).comp (by fun_prop)).differentiable (by simp)
          _).hasDerivAt
      have hw0 : 0 ≤ deriv legWeight (arcDepth D ε t) :=
        Monotone.deriv_nonneg fun u v huv => smoothTransition.monotone (by linarith)
      have hfull : HasDerivAt (fun u => arcDepth D ε u *
          (legWeight (arcDepth D ε u) + (1 - legWeight (arcDepth D ε u)) / k)) _ t :=
        hρ.mul ((hw.comp t hρ).add (((hw.comp t hρ).const_sub 1).div_const k))
      rw [hev.deriv_eq, hfull.deriv]
      obtain ⟨⟨hw1, hw2⟩, -⟩ := legWeight_spec (arcDepth D ε t)
      set W := legWeight (arcDepth D ε t)
      set W' := deriv legWeight (arcDepth D ε t)
      have h1 : 0 ≤ arcDepth D ε t * W' * (1 - 1 / k) := by
        have h' : 0 ≤ 1 - 1 / k := by rw [sub_nonneg, div_le_one (by linarith)]; exact hk
        have := h.pos.trans_le hDle
        positivity
      have h2 : 0 < W + (1 - W) / k := by
        rcases hw1.lt_or_eq with h' | h'
        · have := div_nonneg (sub_nonneg.2 hw2) (zero_le_one.trans hk)
          linarith
        · rw [← h']; simp; linarith
      have : d * (W + (1 - W) / k + arcDepth D ε t * W' * (1 - 1 / k)) < 0 :=
        mul_neg_of_neg_of_pos hd0 (by linarith)
      refine ne_of_lt (lt_of_eq_of_lt ?_ this)
      ring
    · show axialCoord P.1 _ = 0
      rw [(pillowArc_eq_of_le (c := c) (r := r) ht.le).2, legFraming, map_add, map_smul, map_smul,
        he.2, show axialCoord P.1 !₂[(0 : ℝ), 0, 1] = 0 from he.1]
      simp
    · rw [(pillowArc_eq_of_le (c := c) (r := r) ht.le).2]
      intro h0
      have hz := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h0
      have hL := congrArg (lateralCoord P.1) h0
      simp only [legFraming, map_add, map_smul, map_zero, (coord_radialVector_add P.1).1,
        show lateralCoord P.1 !₂[(0 : ℝ), 0, 1] = 0 by simp [lateralCoord_apply]] at hL
      simp [legFraming, radialVector, hν] at hz hL
      rcases hL with hL | hL
      · rw [hL] at hz; norm_num at hz
      · exact hP0 hL
  · have hmid : ∀ u ∈ Ioo (4 / 9 : ℝ) (5 / 9), pillowArc c ν r P Q D ε u =
        (D + ε * (9 * (2 * u - 1) ^ 2)) •
          radialVector (legAngle P + (legAngle Q - legAngle P) * arcShare u) +
        (r * (c / 2 + ν * (c / 2))) • !₂[0, 0, 1] := fun u hu => by
      rw [(pillowArc_eq_of_mid h hu.1.le hu.2.le).1, arcDepth,
        (arcTurn_spec u).2.2.1 hu.1.le hu.2.le]
      ring_nf
    set θ := legAngle P + (legAngle Q - legAngle P) * arcShare t
    have hshare : HasDerivAt arcShare (10 * deriv smoothTransition (10 * t - 9 / 2)) t := by
      have h1 := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
        (10 * t - 9 / 2)).hasDerivAt.comp t
          (((hasDerivAt_id' t).const_mul (10 : ℝ)).sub_const (9 / 2))
      exact h1.congr_deriv (by ring)
    have hrad := (hasDerivAt_radialVector θ).scomp t
      ((hshare.const_mul (legAngle Q - legAngle P)).const_add (legAngle P))
    have hlen := ((((((hasDerivAt_id' t).const_mul 2).sub_const 1).pow 2).const_mul 9).const_mul
      ε).const_add D
    have hev : pillowArc c ν r P Q D ε =ᶠ[𝓝 t] fun u => (D + ε * (9 * (2 * u - 1) ^ 2)) •
        radialVector (legAngle P + (legAngle Q - legAngle P) * arcShare u) +
        (r * (c / 2 + ν * (c / 2))) • !₂[0, 0, 1] := by
      filter_upwards [Ioo_mem_nhds (show 4 / 9 < t by linarith) (show t < 5 / 9 by linarith)]
        with u hu using hmid u hu
    have hv := ((hlen.smul hrad).add_const
      ((r * (c / 2 + ν * (c / 2))) • !₂[(0 : ℝ), 0, 1])).congr_of_eventuallyEq hev
    rw [hv.deriv, (pillowArc_eq_of_mid (c := c) (r := r) h (by linarith) (by linarith)).2]
    obtain ⟨ha, hl, -⟩ := coord_radialVector θ
    obtain ⟨hl', ha', -⟩ := coord_radialVector_add θ
    have hzero : ν • !₂[(0 : ℝ), 0, 1] ≠ 0 := fun h0 => by
      simpa [hν] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h0
    rcases h₁.lt_or_eq with h₁ | rfl
    · refine linearIndependent_of_functional (axialCoord θ).toLinearMap ?_ ?_ hzero
      · simp [θ, ha, ha']
        exact ⟨h.gap_pos.ne', by linarith⟩
      · simp [axialCoord_apply]
    · refine linearIndependent_of_functional (lateralCoord θ).toLinearMap ?_ ?_ hzero
      · have hS : deriv smoothTransition (10 * (1 / 2) - 9 / 2) = 2 := by
          rw [show (10 : ℝ) * (1 / 2) - 9 / 2 = 1 / 2 by norm_num,
            Canon.smoothTransition_hasDerivAt_half.deriv]
        show lateralCoord θ _ ≠ 0
        simp only [Function.comp_apply]
        rw [hS, map_add, map_smul, map_smul, map_smul, hl, hl']
        simp [sub_eq_zero, hne.symm, h.pos.ne']
      · simp [lateralCoord_apply]

/-- The framing of an arc is independent of its velocity. -/
theorem linearIndependent_pillowArc (h : IsArcInterval D ε) (hc : 0 < c) (hP : |P.2| < c)
    (hQ : |Q.2| < c) (hP0 : P.2 ≠ 0) (hQ0 : Q.2 ≠ 0) (hν : ν ≠ 0)
    (hne : legAngle P ≠ legAngle Q) {t : ℝ} (h₀ : -(1 / 2) < t) (h₁ : t < 3 / 2) :
    LinearIndependent ℝ
      ![deriv (pillowArc c ν r P Q D ε) t, pillowArcFraming ν P Q D ε t] := by
  rcases le_or_gt t (1 / 2) with ht | ht
  · exact linearIndependent_pillowArc_of_le h hc hP hQ hP0 hν hne h₀ ht
  have hrev := linearIndependent_pillowArc_of_le (r := r) h hc hQ hP hQ0 hν hne.symm (t := 1 - t)
    (by linarith) (by linarith)
  have hev : pillowArc c ν r P Q D ε =ᶠ[𝓝 t] fun u => pillowArc c ν r Q P D ε (1 - u) := by
    filter_upwards [Ioo_mem_nhds h₀ h₁] with u hu
    exact ((pillowArc_symm h hu.1.le hu.2.le).1).symm
  rw [hev.deriv_eq, deriv_comp_const_sub, ← (pillowArc_symm (c := c) (r := r) h h₀.le h₁.le).2]
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have := LinearIndependent.pair_iff.1 hrev (-a) b (by simpa using hab)
  exact ⟨neg_eq_zero.1 this.1, this.2⟩

end Canon.Skein
