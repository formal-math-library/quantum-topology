import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.NetHeights
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.SnakePicture

/-!
# The lanes of the snake at each height

Below the height of the large sphere the snake has the middle lane and four further strands, each
a function giving the lane at a height: the outer strand through the arc outside, the leg to the
left sphere before and after its maximum, and the leg to the right sphere. From right to left
these are the falling leg, the rising one, the leg to the right sphere and the outer strand.

## Main results

* `Canon.PantsShell.exists_isLowerLanes`
-/

noncomputable section

open Set Function Complex
open scoped ContDiff

namespace Canon.PantsShell

/-- The time of the maximum of the leg to the left sphere. -/
def peakTime : ℝ := 1 / (2 * (9 / 10 + sphereHeight))

/-- The largest height of the leg to the left sphere. -/
def peakHeight : ℝ := leftHeight peakTime

theorem peakTime_mem : peakTime ∈ Ioo (0 : ℝ) (1 / 3) := by
  obtain ⟨a, b⟩ := sphereHeight_mem
  refine ⟨by rw [peakTime]; exact div_pos one_pos (by linarith), ?_⟩
  rw [peakTime, div_lt_iff₀ (by linarith)]
  linarith

theorem peakHeight_eq : peakHeight = -1 / 10 + 1 / (4 * (9 / 10 + sphereHeight)) := by
  have : 0 < 9 / 10 + sphereHeight := by linarith [sphereHeight_mem.1]
  rw [peakHeight, peakTime, leftHeight]
  field_simp
  ring

theorem peakHeight_mem : peakHeight ∈ Ioo (-1 / 20 : ℝ) (1 / 20) := by
  obtain ⟨a, b⟩ := sphereHeight_mem
  rw [peakHeight_eq]
  have h1 : 1 / (4 * (9 / 10 + sphereHeight)) ≤ 1 / 8 := by
    gcongr
    linarith
  have h2 : 1 / (12 : ℝ) ≤ 1 / (4 * (9 / 10 + sphereHeight)) := by
    gcongr
    linarith
  constructor <;> linarith

/-- The lanes at each height below the large sphere: of the outer strand, the falling and the
rising leg to the left sphere, and the leg to the right sphere. -/
structure IsLowerLanes (o d r f : ℝ → ℝ) : Prop where
  continuousOn_outer : ContinuousOn o (Icc snakeLow sphereHeight)
  continuousOn_falling : ContinuousOn d (Icc snakeLow peakHeight)
  continuousOn_rising : ContinuousOn r (Icc (-1 / 10) peakHeight)
  continuousOn_right : ContinuousOn f (Icc (-1 / 10) sphereHeight)
  outer_low : ∀ w ∈ Icc snakeLow (-sphereHeight), o w = outerLane
  falling_low : ∀ w ∈ Icc snakeLow (-sphereHeight), d w = legLane
  outer_arc : ∀ γ ∈ ({shellArc 0, shellArc 2, shellCap} : Set (ℝ → ℂ)), ∀ t ∈ Icc (0 : ℝ) 1,
    Real.log ‖γ t‖ ∈ Icc (-sphereHeight) sphereHeight ∧ o (Real.log ‖γ t‖) = laneOf (γ t)
  falling_arc : ∀ t ∈ Icc peakTime 1, leftHeight t ∈ Icc (-sphereHeight) peakHeight ∧
    d (leftHeight t) = leftLane t
  rising_arc : ∀ t ∈ Icc 0 peakTime, leftHeight t ∈ Icc (-1 / 10) peakHeight ∧
    r (leftHeight t) = leftLane t
  right_arc : ∀ t ∈ Icc (0 : ℝ) 1,
    -1 / 10 + (sphereHeight + 1 / 10) * t ∈ Icc (-1 / 10) sphereHeight ∧
      f (-1 / 10 + (sphereHeight + 1 / 10) * t) = 9 / 5 + (legLane - 9 / 5) * bend t
  exists_outer : ∀ w ∈ Icc (-sphereHeight) sphereHeight,
    ∃ γ ∈ ({shellArc 0, shellArc 2, shellCap} : Set (ℝ → ℂ)), ∃ t ∈ Icc (0 : ℝ) 1,
      Real.log ‖γ t‖ = w
  exists_falling : ∀ w ∈ Icc (-sphereHeight) peakHeight, ∃ t ∈ Icc peakTime 1, leftHeight t = w
  exists_rising : ∀ w ∈ Icc (-1 / 10) peakHeight, ∃ t ∈ Icc 0 peakTime, leftHeight t = w
  exists_right : ∀ w ∈ Icc (-1 / 10) sphereHeight,
    ∃ t ∈ Icc (0 : ℝ) 1, -1 / 10 + (sphereHeight + 1 / 10) * t = w
  outer_mem : ∀ w ∈ Icc snakeLow sphereHeight, o w ∈ Ioo (19 / 10) 8
  falling_mem : ∀ w ∈ Icc snakeLow peakHeight,
    d w ∈ Icc (29 / 20) legLane ∧ (-3 / 10 ≤ w → d w ≤ 17 / 10) ∧
      (w ∈ Icc (-3 / 10) (-1 / 10) → d w = 29 / 20)
  rising_mem : ∀ w ∈ Icc (-1 / 10) peakHeight, r w ∈ Icc (29 / 20) (17 / 10)
  right_mem : ∀ w ∈ Icc (-1 / 10) sphereHeight, f w ∈ Icc legLane (9 / 5)
  falling_lt_rising : ∀ w ∈ Ico (-1 / 10) peakHeight, d w < r w
  meet : d peakHeight = r peakHeight

/-! ### Lanes as functions of the height -/

/-- A function along an interval on which the height is injective is a continuous function of the
height. -/
theorem exists_sweep {h g : ℝ → ℝ} {s : Set ℝ} (hs : IsCompact s) (hh : ContinuousOn h s)
    (hg : ContinuousOn g s) (hinj : InjOn h s) :
    ∃ U : ℝ → ℝ, ContinuousOn U (h '' s) ∧ ∀ t ∈ s, U (h t) = g t := by
  classical
  refine ⟨fun w ↦ g (invFunOn h s w), continuousOn_iff_isClosed.2 fun C hC ↦
    ⟨h '' (s ∩ g ⁻¹' C), ?_, ?_⟩, fun t ht ↦ congrArg g (hinj.leftInvOn_invFunOn ht)⟩
  · exact ((hs.of_isClosed_subset (hg.preimage_isClosed_of_isClosed hs.isClosed hC)
      inter_subset_left).image_of_continuousOn (hh.mono inter_subset_left)).isClosed
  · ext w
    constructor
    · rintro ⟨hC', t, ht, rfl⟩
      have hC' : g (invFunOn h s (h t)) ∈ C := hC'
      rw [hinj.leftInvOn_invFunOn ht] at hC'
      exact ⟨⟨t, ⟨ht, hC'⟩, rfl⟩, t, ht, rfl⟩
    · rintro ⟨⟨t, ⟨ht, hC'⟩, rfl⟩, -⟩
      exact ⟨show g (invFunOn h s (h t)) ∈ C by rwa [hinj.leftInvOn_invFunOn ht], t, ht, rfl⟩

/-- Two functions that agree at a height join to one. -/
theorem exists_glue {a b c : ℝ} {U V : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hU : ContinuousOn U (Icc a b)) (hV : ContinuousOn V (Icc b c)) (h : U b = V b) :
    ∃ W : ℝ → ℝ, ContinuousOn W (Icc a c) ∧ EqOn W U (Icc a b) ∧ EqOn W V (Icc b c) := by
  classical
  have e₁ : EqOn (fun w ↦ if w ≤ b then U w else V w) U (Icc a b) := fun w hw ↦ if_pos hw.2
  have e₂ : EqOn (fun w ↦ if w ≤ b then U w else V w) V (Icc b c) := fun w hw ↦ by
    rcases eq_or_lt_of_le hw.1 with rfl | hlt
    · exact (if_pos le_rfl).trans h
    · exact if_neg hlt.not_ge
  refine ⟨_, ?_, e₁, e₂⟩
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  exact (hU.congr e₁).union_of_isClosed (hV.congr e₂) isClosed_Icc isClosed_Icc

/-- A curve of the upper half plane falling in height gives its lane at each height. -/
theorem exists_fall {γ : ℝ → ℂ} (hd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t)
    (him : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (γ t).im)
    (hrate : ∀ t ∈ Icc (0 : ℝ) 1, (deriv γ t / γ t).re < 0) :
    ∃ U : ℝ → ℝ, ContinuousOn U (Icc (Real.log ‖γ 1‖) (Real.log ‖γ 0‖)) ∧
      Real.log ‖γ 1‖ ≤ Real.log ‖γ 0‖ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Real.log ‖γ t‖ ∈ Icc (Real.log ‖γ 1‖) (Real.log ‖γ 0‖) ∧
        U (Real.log ‖γ t‖) = laneOf (γ t)) ∧
      ∀ w ∈ Icc (Real.log ‖γ 1‖) (Real.log ‖γ 0‖), ∃ t ∈ Icc (0 : ℝ) 1, Real.log ‖γ t‖ = w := by
  have hh := fun t ht ↦ hasDerivAt_log_norm (hd t ht).hasDerivAt (him t ht).ne'
  have hcont : ContinuousOn (fun t ↦ Real.log ‖γ t‖) (Icc 0 1) := fun t ht ↦
    (hh t ht).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (fun t ↦ Real.log ‖γ t‖) (Icc 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [(hh t (Ioo_subset_Icc_self ht)).deriv]
      exact hrate t (Ioo_subset_Icc_self ht)
  have himg := hcont.image_Icc_of_antitoneOn zero_le_one hanti.antitoneOn
  have hlane : ContinuousOn (fun t ↦ laneOf (γ t)) (Icc 0 1) := fun t ht ↦ by
    have hc := (hd t ht).continuousAt
    refine ContinuousAt.continuousWithinAt ?_
    exact (Complex.continuous_im.continuousAt.comp hc).div
      (hc.norm.add (Complex.continuous_re.continuousAt.comp hc))
      (norm_add_re_pos (him t ht).ne').ne'
  obtain ⟨U, hU, he⟩ := exists_sweep isCompact_Icc hcont hlane hanti.injOn
  rw [himg] at hU
  refine ⟨U, hU, hanti.antitoneOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_le_one, fun t ht ↦ ⟨himg.subset ⟨t, ht, rfl⟩, he t ht⟩, fun w hw ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := himg.symm.subset hw
  exact ⟨t, ht, rfl⟩

/-- The arc outside is differentiable. -/
theorem differentiableAt_shellCap {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ shellCap t := by
  by_contra h
  have := rate_shellCap ht
  simp [deriv_zero_of_not_differentiableAt h] at this

/-- There are lanes at each height below the large sphere. -/
theorem exists_isLowerLanes : ∃ o d r f, IsLowerLanes o d r f := by
  obtain ⟨hH1, hH2⟩ := sphereHeight_mem
  obtain ⟨hp0, hp1⟩ := peakTime_mem
  obtain ⟨hk0, hk1⟩ := peakHeight_mem
  have hlow : snakeLow ≤ -sphereHeight := by linarith [snakeLow_lt]
  -- the outer strand
  obtain ⟨U₀, hU₀, hle₀, hm₀, hs₀⟩ := exists_fall (γ := shellArc 0)
    (fun t _ ↦ (contDiff_shellArc 0).differentiable (by simp) t)
    (fun t _ ↦ im_shellArc_pos (by decide) t) (fun t ht ↦ rate_shellArc_zero ht)
  obtain ⟨U₂, hU₂, hle₂, hm₂, hs₂⟩ := exists_fall (γ := shellArc 2)
    (fun t _ ↦ (contDiff_shellArc 2).differentiable (by simp) t)
    (fun t _ ↦ im_shellArc_pos (by decide) t) (fun t ht ↦ rate_rightOuter ht)
  obtain ⟨Uc, hUc, hlec, hmc, hsc⟩ := exists_fall (γ := shellCap)
    (fun t ht ↦ differentiableAt_shellCap ht) (fun t ht ↦ im_shellCap_pos ht)
    (fun t ht ↦ rate_shellCap ht)
  have e0 : Real.log ‖shellArc 0 1‖ = -sphereHeight := by
    rw [log_norm_shellArc_zero, sub_self, log_norm_rightOuter_zero]
  have e2 : Real.log ‖shellArc 2 0‖ = sphereHeight := log_norm_rightOuter_zero
  rw [shellCap_zero, shellCap_one] at hUc hlec hmc hsc
  rw [e0] at hU₀ hle₀ hm₀ hs₀
  rw [e2] at hU₂ hle₂ hm₂ hs₂
  set p := Real.log ‖shellArc 0 0‖
  set q := Real.log ‖shellArc 2 1‖
  obtain ⟨A, hA, hA₀, hA₁⟩ := exists_glue hlow hle₀ (continuousOn_const (c := outerLane)) hU₀ (by
    rw [← e0, (hm₀ 1 (right_mem_Icc.2 zero_le_one)).2, laneOf_shellArc_zero, sub_self,
      laneOf_rightOuter_zero])
  obtain ⟨B, hB, hB₀, hB₁⟩ := exists_glue (hlow.trans hle₀) hlec hA hUc (by
    rw [hA₁ (right_mem_Icc.2 hle₀), (hm₀ 0 (left_mem_Icc.2 zero_le_one)).2]
    have := (hmc 1 (right_mem_Icc.2 zero_le_one)).2
    rw [shellCap_one] at this
    exact this.symm)
  obtain ⟨o, ho, ho₀, ho₁⟩ := exists_glue ((hlow.trans hle₀).trans hlec) hle₂ hB hU₂ (by
    rw [hB₁ (right_mem_Icc.2 hlec), (hm₂ 1 (right_mem_Icc.2 zero_le_one)).2]
    have := (hmc 0 (left_mem_Icc.2 zero_le_one)).2
    rw [shellCap_zero] at this
    exact this)
  -- the legs
  have hcl : Continuous leftLane := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_leftLane t).continuousAt
  have hch : Continuous leftHeight := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_leftHeight t).continuousAt
  have hk : 0 < 9 / 10 + sphereHeight := by linarith
  have hpeak : 2 * (9 / 10 + sphereHeight) * peakTime = 1 := by rw [peakTime]; field_simp
  have hsq : ∀ t, peakHeight - leftHeight t = (9 / 10 + sphereHeight) * (t - peakTime) ^ 2 :=
    fun t ↦ by
      rw [peakHeight, leftHeight, leftHeight]
      linear_combination (t - peakTime) * hpeak
  have hmono : StrictMonoOn leftHeight (Icc 0 peakTime) := fun s hs t ht hst ↦ by
    nlinarith [hsq s, hsq t, mul_pos hk (mul_pos (sub_pos.2 hst)
      (show 0 < 2 * peakTime - s - t by linarith [hs.2, ht.2]))]
  have hanti : StrictAntiOn leftHeight (Icc peakTime 1) := fun s hs t ht hst ↦ by
    nlinarith [hsq s, hsq t, mul_pos hk (mul_pos (sub_pos.2 hst)
      (show 0 < s + t - 2 * peakTime by linarith [hs.1, ht.1]))]
  have h00 : leftHeight 0 = -1 / 10 := by simp [leftHeight]
  have h11 : leftHeight 1 = -sphereHeight := by simp [leftHeight]; ring
  have himgR := hch.continuousOn.image_Icc_of_monotoneOn hp0.le hmono.monotoneOn
  have himgD := hch.continuousOn.image_Icc_of_antitoneOn (show peakTime ≤ 1 by linarith)
    hanti.antitoneOn
  rw [h00] at himgR
  rw [h11] at himgD
  obtain ⟨r, hr, her⟩ := exists_sweep isCompact_Icc hch.continuousOn hcl.continuousOn hmono.injOn
  obtain ⟨D, hD, heD⟩ := exists_sweep isCompact_Icc hch.continuousOn hcl.continuousOn hanti.injOn
  rw [himgR] at hr
  rw [himgD] at hD
  have hle1 : leftLane 1 = legLane := by
    rw [leftLane, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 * 1 by norm_num),
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 4 * 1 - 8 / 3 by norm_num)]
    ring
  have hDk : (-sphereHeight : ℝ) ≤ peakHeight := by
    linarith [himgD.subset ⟨peakTime, left_mem_Icc.2 (by linarith), rfl⟩ |>.1]
  obtain ⟨d, hd, hd₀, hd₁⟩ := exists_glue hlow hDk (continuousOn_const (c := legLane)) hD (by
    rw [← h11, heD 1 (right_mem_Icc.2 (by linarith)), hle1])
  -- the leg to the right sphere
  set k := sphereHeight + 1 / 10 with hk'
  have hkp : 0 < k := by linarith
  let f : ℝ → ℝ := fun w ↦ 9 / 5 + (legLane - 9 / 5) * bend ((w + 1 / 10) / k)
  have hf : Continuous f :=
    continuous_const.add (continuous_const.mul (contDiff_bend_shell.continuous.comp (by fun_prop)))
  have hmemD : ∀ w ∈ Icc (-sphereHeight) peakHeight, ∃ t ∈ Icc peakTime 1, leftHeight t = w :=
    fun w hw ↦ himgD.symm.subset hw
  have hmemR : ∀ w ∈ Icc (-1 / 10) peakHeight, ∃ t ∈ Icc 0 peakTime, leftHeight t = w :=
    fun w hw ↦ himgR.symm.subset hw
  have hdval : ∀ t ∈ Icc peakTime 1, d (leftHeight t) = leftLane t := fun t ht ↦
    (hd₁ (himgD.subset ⟨t, ht, rfl⟩)).trans (heD t ht)
  have hoval : ∀ γ ∈ ({shellArc 0, shellArc 2, shellCap} : Set (ℝ → ℂ)), ∀ t ∈ Icc (0 : ℝ) 1,
      Real.log ‖γ t‖ ∈ Icc (-sphereHeight) sphereHeight ∧
        o (Real.log ‖γ t‖) = laneOf (γ t) := by
    rintro γ (rfl | rfl | rfl) t ht
    · obtain ⟨hm, he⟩ := hm₀ t ht
      refine ⟨⟨hm.1, hm.2.trans (hlec.trans hle₂)⟩, ?_⟩
      rw [ho₀ ⟨hlow.trans hm.1, hm.2.trans hlec⟩, hB₀ ⟨hlow.trans hm.1, hm.2⟩, hA₁ hm, he]
    · obtain ⟨hm, he⟩ := hm₂ t ht
      exact ⟨⟨(hle₀.trans hlec).trans hm.1, hm.2⟩, (ho₁ hm).trans he⟩
    · obtain ⟨hm, he⟩ := hmc t ht
      refine ⟨⟨hle₀.trans hm.1, hm.2.trans hle₂⟩, ?_⟩
      rw [ho₀ ⟨(hlow.trans hle₀).trans hm.1, hm.2⟩, hB₁ hm, he]
  have hocov : ∀ w ∈ Icc (-sphereHeight) sphereHeight,
      ∃ γ ∈ ({shellArc 0, shellArc 2, shellCap} : Set (ℝ → ℂ)), ∃ t ∈ Icc (0 : ℝ) 1,
        Real.log ‖γ t‖ = w := fun w hw ↦ by
    rcases le_total w p with h | h
    · exact ⟨_, .inl rfl, hs₀ w ⟨hw.1, h⟩⟩
    rcases le_total w q with h' | h'
    · exact ⟨_, .inr (.inr rfl), hsc w ⟨h, h'⟩⟩
    · exact ⟨_, .inr (.inl rfl), hs₂ w ⟨h', hw.2⟩⟩
  have holow : ∀ w ∈ Icc snakeLow (-sphereHeight), o w = outerLane := fun w hw ↦ by
    rw [ho₀ ⟨hw.1, hw.2.trans (hle₀.trans hlec)⟩, hB₀ ⟨hw.1, hw.2.trans hle₀⟩, hA₀ hw]
  refine ⟨o, d, r, f, ⟨ho, hd, hr, hf.continuousOn, holow, fun w hw ↦ hd₀ hw, hoval,
    fun t ht ↦ ⟨himgD.subset ⟨t, ht, rfl⟩, hdval t ht⟩,
    fun t ht ↦ ⟨himgR.subset ⟨t, ht, rfl⟩, her t ht⟩, fun t ht ↦ ⟨⟨?_, ?_⟩, ?_⟩, hocov, hmemD,
    hmemR, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_,
    fun w hw ↦ ?_, ?_⟩⟩
  · nlinarith [ht.1]
  · nlinarith [ht.2]
  · show 9 / 5 + (legLane - 9 / 5) * bend ((-1 / 10 + k * t + 1 / 10) / k) = _
    rw [show (-1 / 10 + k * t + 1 / 10) / k = t by field_simp; ring]
  · refine ⟨(w + 1 / 10) / k, ⟨div_nonneg (by linarith [hw.1]) hkp.le,
      (div_le_one hkp).2 (by linarith [hw.2])⟩, ?_⟩
    field_simp
    ring
  · rcases le_total w (-sphereHeight) with h | h
    · rw [holow w ⟨hw.1, h⟩, outerLane]
      constructor <;> linarith [sqrt_three_mem.1, sqrt_three_mem.2]
    obtain ⟨γ, hγ, t, ht, rfl⟩ := hocov w ⟨h, hw.2⟩
    rw [(hoval γ hγ t ht).2]
    rcases hγ with rfl | rfl | rfl
    · rw [laneOf_shellArc_zero]
      have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact ⟨lt_laneOf_of_far (im_rightOuter_pos _) (outer_bounds ht').1,
        laneOf_rightOuter_lt ht'⟩
    · exact ⟨lt_laneOf_of_far (im_rightOuter_pos _) (outer_bounds ht).1, laneOf_rightOuter_lt ht⟩
    · exact ⟨lt_laneOf_shellCap ht, laneOf_shellCap_lt ht⟩
  · rcases le_total w (-sphereHeight) with h | h
    · rw [hd₀ ⟨hw.1, h⟩]
      refine ⟨⟨?_, le_rfl⟩, fun h' ↦ ?_, fun h' ↦ ?_⟩
      · unfold legLane; linarith [sqrt_three_mem.1]
      · linarith
      · linarith [h'.1]
    obtain ⟨t, ht, rfl⟩ := hmemD w ⟨h, hw.2⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hp0.le.trans ht.1, ht.2⟩
    rw [hdval t ht]
    refine ⟨⟨leftLane_ge t, (leftLane_le t).1⟩, fun h' ↦ (leftLane_le t).2 ?_, fun h' ↦ ?_⟩
    · exact not_lt.1 fun hc ↦ h'.not_gt ((leftLeg_position ht01).2.2 hc)
    · refine (leftLeg_position ht01).2.1 ?_
        (not_lt.1 fun hc ↦ h'.1.not_gt ((leftLeg_position ht01).2.2 hc))
      exact not_lt.1 fun hc ↦
        h'.2.not_gt ((leftLeg_position ht01).1 hc (hp0.trans_le ht.1))
  · obtain ⟨t, ht, rfl⟩ := hmemR w hw
    rw [her t ht]
    exact ⟨leftLane_ge t, (leftLane_le t).2 (by linarith [ht.2])⟩
  · exact rightLane_mem _
  · -- at one height the falling leg has gone further to the middle than the rising one
    obtain ⟨s, hs, hsw⟩ := hmemR w ⟨hw.1, hw.2.le⟩
    obtain ⟨t, ht, htw⟩ := hmemD w ⟨by linarith [hw.1], hw.2.le⟩
    rw [← htw, hdval t ht, htw, ← hsw, her s hs]
    have hsp : s < peakTime := hs.2.lt_of_ne fun e ↦ hw.2.ne (by rw [← hsw, e]; rfl)
    have ht3 : t ≤ 2 / 3 := not_lt.1 fun hc ↦ by
      have := (leftLeg_position ⟨by linarith [ht.1], ht.2⟩).2.2 hc
      linarith [hw.1]
    rw [leftLane, leftLane, Real.smoothTransition.zero_of_nonpos
      (show 4 * t - 8 / 3 ≤ 0 by linarith), Real.smoothTransition.zero_of_nonpos
      (show 4 * s - 8 / 3 ≤ 0 by linarith)]
    have hlt : Real.smoothTransition (3 * s) < Real.smoothTransition (3 * t) := by
      rcases le_or_gt t (1 / 3) with h' | h'
      · exact smoothTransition_strictMonoOn ⟨by linarith [hs.1], by linarith⟩
          ⟨by linarith [ht.1], by linarith⟩ (by linarith [ht.1])
      · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t by linarith)]
        exact Real.smoothTransition.lt_one_of_lt_one (by linarith)
    linarith
  · rw [show peakHeight = leftHeight peakTime from rfl,
      hdval _ (left_mem_Icc.2 (by linarith)), her _ (right_mem_Icc.2 hp0.le)]

end Canon.PantsShell

end
