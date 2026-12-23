import Canon.Other.Proofs.Lemmas.Skein.Encircling.Crossing
import Canon.Other.Proofs.Lemmas.Skein.Encircling.LoopChart

/-!
# The two smoothings at the crossing of a round loop with a lifted strand

Outside the chart at the crossing the loop and the lifted strand are unchanged. Inside, either
smoothing is a piece of the strand that runs once along the loop, in one of the two senses.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space)

/-- The strand lifted towards the loop. -/
def liftPath (y : ℝ) : ℝ × ℝ := (11 / 16 * liftBump y, 0)

/-- The angle of the framing of the lifted strand. -/
def liftAngle (y : ℝ) : ℝ := π / 2 * liftBump y

/-- The loop round the straight strands at the positions `X`, and the lifted strand. -/
def liftedSet (X : Finset ℝ) : Set (Space × Space) :=
  framedGraph liftPath (angleFrame liftAngle) ∪ (lineSet X ∪ meridianSet (3 / 4))

variable {e : ℝ} {X : Finset ℝ}

lemma liftPath_of_le {y : ℝ} (h : |y| ≤ 1 / 8) :
    liftPath y = polarPt (11 / 16) 0 ∧ angleFrame liftAngle y = polarPt 1 0 := by
  simp [liftPath, liftAngle, polarPt, angleFrame, liftBump_eq_one h]

lemma loopPos_eq_polarPt (he : e = 1 ∨ e = -1) (σ : ℝ) :
    loopPos e σ = polarPt (loopRadius σ * liftBump (loopHeight σ)) (e * runAngle σ) := by
  rcases he with rfl | rfl <;> simp [loopPos, polarPt]

lemma angleFrame_loopAngle {σ : ℝ} (h : liftBump (loopHeight σ) = 1) :
    angleFrame (loopAngle e) σ = polarPt 1 (e * runAngle σ) := by
  simp [angleFrame, loopAngle, polarPt, h, sin_add, cos_add]

lemma mem_memberSet_loopFamily {q : Space × Space} :
    q ∈ memberSet (loopFamily e) 0 ↔ ∃ σ,
      (graphPt (loopPos e σ) (loopHeight σ), graphPt (angleFrame (loopAngle e) σ) 0) = q := by
  simp [memberSet, loopFamily, loopBlend, smoothTransition.zero_of_nonpos]

lemma running_start {σ : ℝ} (h : finishPos σ ≤ -(1 / 2)) :
    runAngle σ = 4 * π * loopWidth * upperArc (startPos σ) ∧
      runHeight σ = loopWidth * lowerArc (startPos σ) ∧
      loopRadius σ = 3 / 4 - bend (upperArc (startPos σ) ^ 2) := by
  obtain ⟨e1, e2⟩ := arcs_of_le_neg_half h
  refine ⟨by rw [runAngle, e1, sub_zero], by rw [runHeight, e1, add_zero], ?_⟩
  rw [loopRadius, e2, bend_eq_zero (s := finishPos σ ^ 2) (by nlinarith), sub_zero]

lemma running_finish {σ : ℝ} (h : 1 / 2 ≤ startPos σ) :
    runAngle σ = 2 * π + 4 * π * loopWidth * lowerArc (finishPos σ) ∧
      runHeight σ = loopWidth * upperArc (finishPos σ) ∧
      loopRadius σ = 3 / 4 - bend (lowerArc (finishPos σ) ^ 2) := by
  obtain ⟨e1, e2⟩ := arcs_of_half_le h
  refine ⟨?_, by rw [runHeight, e2, zero_add], ?_⟩
  · have hw : loopWidth * (startPos σ - finishPos σ) = 1 / 2 := by
      rw [startPos_sub_finishPos, loopWidth]; norm_num
    rw [runAngle, e1]
    linear_combination (4 * π) * hw - (4 * π * loopWidth) * upperArc_add_lowerArc (finishPos σ)
  · rw [loopRadius, e1, bend_eq_zero (s := startPos σ ^ 2) (by nlinarith), sub_zero]

lemma abs_arcs_of_lt_one {u : ℝ} (h : |u| < 1) : |upperArc u| < 1 ∧ |lowerArc u| < 1 := by
  rcases lt_or_ge |u| (1 / 2) with h' | h'
  · exact abs_arcs_lt_one h'
  rcases le_abs.1 h' with h' | h'
  · simp [(arcs_of_half_le h').1, (arcs_of_half_le h').2, h]
  · simp [(arcs_of_le_neg_half (by linarith : u ≤ -(1 / 2))).1,
      (arcs_of_le_neg_half (by linarith : u ≤ -(1 / 2))).2, h]

/-- A point of the running strand as a point of the chart. -/
lemma runPoint_eq (he : e = 1 ∨ e = -1) {σ a c : ℝ} (ha : |a| < 1) (hc : |c| < 1)
    (hT : polarPt 1 (e * runAngle σ) = polarPt 1 (4 * π * loopWidth * (e * a)))
    (hy : runHeight σ = loopWidth * c) (hr : loopRadius σ = 3 / 4 - bend (a ^ 2)) :
    !₂[e * a, c, 0] ∈ modelBox ∧
      (graphPt (loopPos e σ) (loopHeight σ), graphPt (angleFrame (loopAngle e) σ) 0) =
        (loopChart !₂[e * a, c, 0], fderiv ℝ loopChart !₂[e * a, c, 0] vertical) := by
  have hbox : !₂[e * a, c, 0] ∈ modelBox := fun i => by
    fin_cases i
    · rcases he with rfl | rfl <;> simpa
    · simpa
    · simp
  refine ⟨hbox, ?_⟩
  have hsq : (e * a) ^ 2 = a ^ 2 := by rcases he with rfl | rfl <;> ring
  have hv : |runHeight σ| ≤ 1 / 32 := by
    rw [hy, loopWidth, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 256)]
    linarith [abs_nonneg c]
  have hH : loopHeight σ = loopWidth * c := by rw [loopHeight, spreadHeight_of_abs_le hv, hy]
  have hb : liftBump (loopHeight σ) = 1 :=
    liftBump_eq_one (by rw [hH, ← hy]; linarith)
  rw [chart_apply hbox (h := -bend (a ^ 2)) (by simp [hsq])
      (by simpa using bend_sq_mem a), angleFrame_loopAngle hb, loopPos_eq_polarPt he, hb, mul_one,
    hr, hH, sub_eq_add_neg]
  refine Prod.ext ?_ (congrArg (graphPt · 0) hT)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hT
  simp only [polarPt, one_mul, neg_inj] at h1 h2
  simp [polarPt, h1, h2]

lemma mem_graphModel_iff (he : e = 1 ∨ e = -1) {p : Space} :
    p ∈ graphModel e ↔ ∃ a c, p = !₂[e * a, c, 0] ∧
      ∃ u, (a = upperArc u ∧ c = lowerArc u) ∨ (a = lowerArc u ∧ c = upperArc u) := by
  have hw : ∀ u, smoothingWidth (e * u) = smoothingWidth u := fun u => by
    rcases he with rfl | rfl <;> simp [smoothingWidth]
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have habs : ∀ u, |e * u| = |u| := fun u => by rcases he with rfl | rfl <;> simp
  constructor
  · rintro ⟨h, h2⟩
    refine ⟨e * p 0, p 1, ?_, e * p 0 + p 1, ?_⟩
    · ext i; fin_cases i <;> simp [← mul_assoc, hee, h2]
    · rw [show p 0 + e * p 1 = e * (e * p 0 + p 1) by linear_combination (-p 0) * hee, hw,
        show p 0 - e * p 1 = e * (e * p 0 - p 1) by linear_combination (-p 0) * hee, habs,
        abs_eq (smoothingWidth_pos _).le] at h
      simp only [upperArc, lowerArc]
      rcases h with h | h
      · exact .inl ⟨by linarith, by linarith⟩
      · exact .inr ⟨by linarith, by linarith⟩
  · rintro ⟨a, c, rfl, u, h⟩
    refine ⟨?_, rfl⟩
    show |e * a - e * c| = smoothingWidth (e * a + e * c)
    have hs : smoothingWidth (e * a + e * c) = smoothingWidth u := by
      rw [← mul_add, hw]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [upperArc_add_lowerArc]
      · rw [add_comm, upperArc_add_lowerArc]
    rw [hs, ← mul_sub, habs]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [upperArc, lowerArc]
    · rw [abs_eq (smoothingWidth_pos _).le]; left; ring
    · rw [abs_eq (smoothingWidth_pos _).le]; right; ring

lemma runPoint_start (he : e = 1 ∨ e = -1) {σ : ℝ} (h : finishPos σ ≤ -(1 / 2))
    (ha : |upperArc (startPos σ)| < 1) (hc : |lowerArc (startPos σ)| < 1) :
    !₂[e * upperArc (startPos σ), lowerArc (startPos σ), 0] ∈ modelBox ∧
      (graphPt (loopPos e σ) (loopHeight σ), graphPt (angleFrame (loopAngle e) σ) 0) =
        (loopChart !₂[e * upperArc (startPos σ), lowerArc (startPos σ), 0],
          fderiv ℝ loopChart !₂[e * upperArc (startPos σ), lowerArc (startPos σ), 0] vertical) := by
  obtain ⟨hT, hy, hr⟩ := running_start h
  refine runPoint_eq he ha hc ?_ hy hr
  rw [hT]; congr 1; ring

lemma runPoint_finish (he : e = 1 ∨ e = -1) {σ : ℝ} (h : 1 / 2 ≤ startPos σ)
    (ha : |lowerArc (finishPos σ)| < 1) (hc : |upperArc (finishPos σ)| < 1) :
    !₂[e * lowerArc (finishPos σ), upperArc (finishPos σ), 0] ∈ modelBox ∧
      (graphPt (loopPos e σ) (loopHeight σ), graphPt (angleFrame (loopAngle e) σ) 0) =
        (loopChart !₂[e * lowerArc (finishPos σ), upperArc (finishPos σ), 0],
          fderiv ℝ loopChart !₂[e * lowerArc (finishPos σ), upperArc (finishPos σ), 0] vertical) :=
              by
  obtain ⟨hT, hy, hr⟩ := running_finish h
  refine runPoint_eq he ha hc ?_ hy hr
  rw [hT]
  rcases he with rfl | rfl
  · rw [one_mul, one_mul, add_comm, polarPt_add_two_pi]
  · rw [← polarPt_add_two_pi 1 (-1 * _)]; congr 1; ring

/-- Every point of a smoothing in the chart is on the running strand. -/
lemma chartImage_graphModel_subset (he : e = 1 ∨ e = -1) :
    chartImage loopChart (graphModel e) ⊆ memberSet (loopFamily e) 0 := by
  rintro _ ⟨p, ⟨hp, hbox⟩, rfl⟩
  obtain ⟨a, c, rfl, u, h⟩ := (mem_graphModel_iff he).1 hp
  have ha : |a| < 1 := by
    have := hbox 0
    rcases he with rfl | rfl <;> simpa using this
  have hc : |c| < 1 := by simpa using hbox 1
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  have hu := upperArc_add_lowerArc u
  rw [mem_memberSet_loopFamily]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hs : startPos (loopWidth * u - 1 / 4) = u := by
      rw [startPos, sub_add_cancel, mul_div_cancel_left₀ _ loopWidth_pos.ne']
    have hf : finishPos (loopWidth * u - 1 / 4) ≤ -(1 / 2) := by
      linarith [startPos_sub_finishPos (loopWidth * u - 1 / 4)]
    refine ⟨loopWidth * u - 1 / 4, ?_⟩
    simpa only [hs] using (runPoint_start he hf (by rwa [hs]) (by rwa [hs])).2
  · have hf : finishPos (loopWidth * u + 1 / 4) = u := by
      rw [finishPos, add_sub_cancel_right, mul_div_cancel_left₀ _ loopWidth_pos.ne']
    have hs : 1 / 2 ≤ startPos (loopWidth * u + 1 / 4) := by
      linarith [startPos_sub_finishPos (loopWidth * u + 1 / 4)]
    refine ⟨loopWidth * u + 1 / 4, ?_⟩
    simpa only [hf] using (runPoint_finish he hs (by rwa [hf]) (by rwa [hf])).2

lemma lineSet_notMem_loopBox (hX : ∀ x ∈ X, x < 0) {q : Space × Space} (hq : q ∈ lineSet X) :
    q.1 ∉ loopChart '' modelBox := fun h => by
  obtain ⟨r, t, y, hr, ht, -, e'⟩ := exists_of_mem_loopBox h
  have h0 : q.1 0 = r * cos t := congrArg (fun p : Space => p 0) e'
  have hct : 0 < cos t := cos_pos_of_mem_Ioo (abs_lt.1 (ht.trans_le (by
    rw [loopWidth]; linarith [pi_pos])))
  linarith [hX _ hq.1, mul_pos hr hct]

lemma notMem_loopBox_of_height {p : Space} (h : loopWidth ≤ |p 1|) :
    p ∉ loopChart '' modelBox := fun hp => by
  obtain ⟨r, t, y, -, -, hy, rfl⟩ := exists_of_mem_loopBox hp
  exact absurd h (not_le.2 (by simpa using hy))

lemma notMem_loopBox_of_angle {T : ℝ} (h1 : 4 * π * loopWidth ≤ T)
    (h2 : T ≤ 2 * π - 4 * π * loopWidth) (he : e = 1 ∨ e = -1) (y : ℝ) :
    graphPt (polarPt (3 / 4) (e * T)) y ∉ loopChart '' modelBox := fun hp => by
  obtain ⟨r, t, y', hr, ht, -, e'⟩ := exists_of_mem_loopBox hp
  obtain ⟨-, hc, -⟩ := polarPt_inj (by norm_num) hr (Prod.ext (congrArg (fun p : Space => p 0) e')
    (congrArg (fun p : Space => p 2) e'))
  have hw : 0 < 4 * π * loopWidth ∧ 4 * π * loopWidth < π := by
    rw [loopWidth]; constructor <;> linarith [pi_pos]
  have h3 : cos (4 * π * loopWidth) < cos t := by
    rw [← cos_abs t]
    exact strictAntiOn_cos ⟨abs_nonneg t, (ht.trans hw.2).le⟩ ⟨hw.1.le, hw.2.le⟩ ht
  have h4 : cos T ≤ cos (4 * π * loopWidth) := by
    rcases le_or_gt T π with hT | hT
    · exact cos_le_cos_of_nonneg_of_le_pi hw.1.le hT h1
    · rw [← cos_two_pi_sub T]
      exact cos_le_cos_of_nonneg_of_le_pi hw.1.le (by linarith) (by linarith)
  have h5 : cos (e * T) = cos T := by rcases he with rfl | rfl <;> simp
  linarith

/-- At the crossing the loop and the lifted strand are the model crossing. -/
lemma chartImage_crossingModel (hX : ∀ x ∈ X, x < 0) :
    {q ∈ liftedSet X | q.1 ∈ loopChart '' modelBox} = chartImage loopChart crossingModel := by
  have hw : (0 : ℝ) < 4 * π * loopWidth := by have := loopWidth_pos; positivity
  have hb0 : bend (0 ^ 2) = 1 / 16 := by simp [bend, smoothTransition.one_of_one_le]
  ext q
  constructor
  · rintro ⟨⟨y, rfl⟩ | hq | ⟨t, rfl⟩, hU⟩
    · obtain ⟨r, t, y', -, -, hy, e'⟩ := exists_of_mem_loopBox hU
      obtain rfl : y = y' := congrArg (fun p : Space => p 1) e'
      obtain ⟨e1, e2⟩ := liftPath_of_le (y := y) (by rw [loopWidth] at hy; linarith)
      have hbox : !₂[0, y / loopWidth, 0] ∈ modelBox := fun i => by
        fin_cases i
        · simp
        · simpa [abs_div, abs_of_pos loopWidth_pos, div_lt_one loopWidth_pos] using hy
        · simp
      refine ⟨_, ⟨.inr ⟨rfl, rfl⟩, hbox⟩, ?_⟩
      show (loopChart _, fderiv ℝ loopChart _ vertical) =
        (graphPt (liftPath y) y, graphPt (angleFrame liftAngle y) 0)
      rw [chart_apply hbox (h := -(1 / 16)) (by simp [← hb0]) (by norm_num), e1, e2]
      simp [mul_div_cancel₀ _ loopWidth_pos.ne']
      norm_num
    · exact absurd hU (lineSet_notMem_loopBox hX hq)
    · obtain ⟨r, t', y, hr, ht, -, e'⟩ := exists_of_mem_loopBox hU
      obtain ⟨-, hc, hs⟩ := polarPt_inj (by norm_num) hr
        (Prod.ext (congrArg (fun p : Space => p 0) e') (congrArg (fun p : Space => p 2) e'))
      have hbox : !₂[t' / (4 * π * loopWidth), 0, bend ((t' / (4 * π * loopWidth)) ^ 2)] ∈
          modelBox := fun i => by
        fin_cases i
        · show |t' / (4 * π * loopWidth)| < 1
          rwa [abs_div, abs_of_pos hw, div_lt_one hw]
        · simp
        · show |bend ((t' / (4 * π * loopWidth)) ^ 2)| < 1
          rw [abs_of_nonneg (bend_nonneg _)]
          linarith [bend_le ((t' / (4 * π * loopWidth)) ^ 2)]
      refine ⟨_, ⟨.inl ⟨rfl, rfl⟩, hbox⟩, ?_⟩
      show (loopChart _, fderiv ℝ loopChart _ vertical) = _
      rw [chart_apply hbox (h := 0) (by simp) (by norm_num)]
      simp [circlePt_eq, polarPt, mul_div_cancel₀ _ hw.ne', hc, hs]
  · rintro ⟨p, ⟨hp, hbox⟩, rfl⟩
    refine ⟨?_, mem_image_of_mem _ hbox⟩
    show (loopChart p, fderiv ℝ loopChart p vertical) ∈ liftedSet X
    rcases hp with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · refine .inr (.inr ⟨4 * π * loopWidth * p 0, ?_⟩)
      show (circlePt _ _, circlePt _ _) = _
      rw [chart_apply hbox (h := 0) (by rw [h2, sub_self]) (by norm_num), h1]
      simp [circlePt_eq]
    · refine .inl ⟨loopWidth * p 1, ?_⟩
      obtain ⟨e1, e2⟩ := liftPath_of_le (y := loopWidth * p 1) (by
        rw [abs_mul, abs_of_pos loopWidth_pos, loopWidth]; linarith [hbox 1])
      show (graphPt _ _, graphPt _ _) = _
      rw [chart_apply hbox (h := -(1 / 16)) (by rw [h2, h0, hb0]; ring) (by norm_num), e1, e2, h0]
      norm_num

lemma liftedPoint_of_height {σ y : ℝ} (hH : loopHeight σ = y) (hr : loopRadius σ = 11 / 16)
    (hT : sin (e * runAngle σ) = 0 ∧ cos (e * runAngle σ) = 1) (he : e = 1 ∨ e = -1) :
    loopPos e σ = liftPath y ∧ angleFrame (loopAngle e) σ = angleFrame liftAngle y := by
  rw [loopPos_eq_polarPt he, hr, hH]
  simp [polarPt, liftPath, angleFrame, loopAngle, liftAngle, hH, sin_add, cos_add, hT.1, hT.2]

/-- Away from the crossing the running strand is on the loop or on the lifted strand. -/
lemma runPoint_outside (he : e = 1 ∨ e = -1) {σ : ℝ} (h1 : 1 ≤ |startPos σ|)
    (h2 : 1 ≤ |finishPos σ|) :
    (graphPt (loopPos e σ) (loopHeight σ), graphPt (angleFrame (loopAngle e) σ) 0) ∈ liftedSet X ∧
      graphPt (loopPos e σ) (loopHeight σ) ∉ loopChart '' modelBox := by
  have hd := startPos_sub_finishPos σ
  have hw := loopWidth_pos
  have hws : loopWidth * startPos σ = σ + 1 / 4 := mul_div_cancel₀ _ hw.ne'
  have hwf : loopWidth * finishPos σ = σ - 1 / 4 := mul_div_cancel₀ _ hw.ne'
  have hH : ∀ {a v : ℝ}, a = loopWidth * v → 1 ≤ |v| → loopWidth ≤ |spreadHeight a| :=
      fun {a v} ha hv => by
    have hsw : spreadHeight loopWidth = loopWidth ∧ spreadHeight (-loopWidth) = -loopWidth :=
      ⟨spreadHeight_of_abs_le (by norm_num [loopWidth]),
        spreadHeight_of_abs_le (by norm_num [loopWidth])⟩
    rcases le_abs.1 hv with hv | hv
    · exact le_abs.2 (.inl (hsw.1 ▸ strictMono_spreadHeight.monotone (by rw [ha]; nlinarith)))
    · refine le_abs.2 (.inr (le_neg.1 ?_))
      exact (strictMono_spreadHeight.monotone (show a ≤ -loopWidth by rw [ha]; nlinarith)).trans_eq
        hsw.2
  rcases le_abs.1 h1 with hs | hs
  · rcases le_abs.1 h2 with hf | hf
    · obtain ⟨hT, hy, hr⟩ := running_of_ge (σ := σ) (by linarith)
      obtain ⟨e1, e2⟩ := liftedPoint_of_height (e := e) (σ := σ) rfl hr (by
        rw [hT]; rcases he with rfl | rfl <;> simp) he
      refine ⟨.inl ⟨loopHeight σ, ?_⟩, notMem_loopBox_of_height ?_⟩
      · show (graphPt _ _, graphPt _ _) = _
        rw [e1, e2]
      · simpa [loopHeight] using hH (v := finishPos σ) (hy.trans hwf.symm) h2
    · obtain ⟨hT, hy, hr⟩ := running_of_mid (σ := σ) (by linarith) (by linarith)
      have hy' : loopHeight σ = 0 := by
        rw [loopHeight, hy, spreadHeight_of_abs_le (by norm_num)]
      have hb : liftBump (loopHeight σ) = 1 := liftBump_eq_one (by rw [hy']; norm_num)
      rw [angleFrame_loopAngle hb, loopPos_eq_polarPt he, hb, mul_one, hr, hy']
      refine ⟨.inr (.inr ⟨e * runAngle σ, rfl⟩), notMem_loopBox_of_angle ?_ ?_ he 0⟩ <;>
      · rw [hT, ← hws]; nlinarith [pi_pos, mul_pos pi_pos hw]
  · obtain ⟨hT, hy, hr⟩ := running_of_le (σ := σ) (by linarith)
    obtain ⟨e1, e2⟩ := liftedPoint_of_height (e := e) (σ := σ) rfl hr (by simp [hT]) he
    refine ⟨.inl ⟨loopHeight σ, ?_⟩, notMem_loopBox_of_height ?_⟩
    · show (graphPt _ _, graphPt _ _) = _
      rw [e1, e2]
    · simpa [loopHeight] using hH (v := startPos σ) (hy.trans hws.symm) h1

/-- Every point of the loop and of the lifted strand away from the crossing is on the running
strand. -/
lemma exists_runPoint (he : e = 1 ∨ e = -1) {q : Space × Space}
    (hq : q ∈ framedGraph liftPath (angleFrame liftAngle) ∪ meridianSet (3 / 4))
    (hU : q.1 ∉ loopChart '' modelBox) : q ∈ memberSet (loopFamily e) 0 := by
  rw [mem_memberSet_loopFamily]
  have hw := loopWidth_pos
  rcases hq with ⟨y, rfl⟩ | ⟨t, rfl⟩
  · have hy : loopWidth ≤ |y| := by
      by_contra hcon
      apply hU
      obtain ⟨e1, -⟩ := liftPath_of_le (y := y) (by rw [loopWidth] at hcon; linarith)
      show graphPt _ _ ∈ _
      rw [e1]
      exact mem_loopBox (by norm_num [abs_le])
        (by rw [abs_zero]; positivity) (not_le.1 hcon)
    obtain ⟨v, rfl⟩ := surjective_spreadHeight y
    have hv : loopWidth ≤ |v| := by
      by_contra hcon
      rw [spreadHeight_of_abs_le (v := v) (by rw [loopWidth] at hcon; linarith)] at hy
      exact hcon hy
    rcases le_abs.1 hv with hv | hv
    · obtain ⟨hT, hy', hr⟩ := running_of_ge (σ := v + 1 / 4) (by
        rw [finishPos, add_sub_cancel_right, le_div_iff₀ hw]; linarith)
      obtain ⟨e1, e2⟩ := liftedPoint_of_height (e := e) (σ := v + 1 / 4)
        (y := spreadHeight v) (by rw [loopHeight, hy', add_sub_cancel_right]) hr (by
          rw [hT]; rcases he with rfl | rfl <;> simp) he
      exact ⟨v + 1 / 4, by rw [e1, e2, loopHeight, hy', add_sub_cancel_right]⟩
    · obtain ⟨hT, hy', hr⟩ := running_of_le (σ := v - 1 / 4) (by
        rw [startPos, sub_add_cancel, div_le_iff₀ hw]; linarith)
      obtain ⟨e1, e2⟩ := liftedPoint_of_height (e := e) (σ := v - 1 / 4)
        (y := spreadHeight v) (by rw [loopHeight, hy', sub_add_cancel]) hr (by rw [hT]; simp) he
      exact ⟨v - 1 / 4, by rw [e1, e2, loopHeight, hy', sub_add_cancel]⟩
  · obtain ⟨T, ⟨hT0, hT2⟩, hper⟩ : ∃ T, T ∈ Ico 0 (2 * π) ∧
        ∀ r, polarPt r (e * T) = polarPt r t := by
      refine ⟨toIcoMod two_pi_pos 0 (e * t), by
        simpa using toIcoMod_mem_Ico two_pi_pos 0 (e * t), fun r => ?_⟩
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      generalize toIcoDiv two_pi_pos 0 (e * t) = k
      rcases he with rfl | rfl
      · simp only [polarPt, one_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
      · simp only [polarPt, show -1 * (-1 * t - (k : ℝ) * (2 * π)) = t + k * (2 * π) by ring,
          cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    have hU' : graphPt (polarPt (3 / 4) (e * T)) 0 ∉ loopChart '' modelBox := by
      rw [hper, ← circlePt_eq]; exact hU
    have hT1 : 4 * π * loopWidth ≤ T := by
      by_contra hcon
      exact hU' (mem_loopBox (by norm_num) (by
        rw [abs_mul, show |e| = 1 by rcases he with rfl | rfl <;> simp, one_mul,
          abs_of_nonneg hT0]
        exact not_le.1 hcon) (by simpa using hw))
    have hT3 : T ≤ 2 * π - 4 * π * loopWidth := by
      by_contra hcon
      refine hU' ?_
      rw [show polarPt (3 / 4) (e * T) = polarPt (3 / 4) (e * (T - 2 * π)) by
        rcases he with rfl | rfl <;> simp [polarPt, cos_sub_two_pi, sin_sub_two_pi]]
      exact mem_loopBox (by norm_num) (by
        rw [abs_mul, show |e| = 1 by rcases he with rfl | rfl <;> simp, one_mul,
          abs_of_nonpos (by linarith)]
        linarith [not_le.1 hcon]) (by simpa using hw)
    have hπ : (0 : ℝ) < 4 * π := by positivity
    obtain ⟨h1, hy, hr⟩ := running_of_mid (σ := T / (4 * π) - 1 / 4)
      (by rw [startPos, sub_add_cancel, le_div_iff₀ hw, le_div_iff₀ hπ]; nlinarith [pi_pos])
      (by rw [finishPos, div_le_iff₀ hw, show T / (4 * π) - 1 / 4 - 1 / 4 =
            (T - 2 * π) / (4 * π) by field_simp; ring, div_le_iff₀ hπ]; nlinarith [pi_pos])
    have hy' : loopHeight (T / (4 * π) - 1 / 4) = 0 := by
      rw [loopHeight, hy, spreadHeight_of_abs_le (by norm_num)]
    have hb : liftBump (loopHeight (T / (4 * π) - 1 / 4)) = 1 :=
      liftBump_eq_one (by rw [hy']; norm_num)
    rw [sub_add_cancel, mul_div_cancel₀ _ hπ.ne'] at h1
    refine ⟨T / (4 * π) - 1 / 4, ?_⟩
    rw [angleFrame_loopAngle hb, loopPos_eq_polarPt he, hb, mul_one, hr, h1, hy', hper, hper]
    rfl

/-- Outside the crossing together with a smoothing, the loop and the lifted strand are the strand
that runs along the loop. -/
lemma smoothed_eq (he : e = 1 ∨ e = -1) (hX : ∀ x ∈ X, x < 0) :
    {q ∈ liftedSet X | q.1 ∉ loopChart '' modelBox} ∪ chartImage loopChart (graphModel e) =
      memberSet (loopFamily e) 0 ∪ lineSet X := by
  ext q
  constructor
  · rintro (⟨hq | hq | hq, hU⟩ | hq)
    exacts [.inl (exists_runPoint he (.inl hq) hU), .inr hq,
      .inl (exists_runPoint he (.inr hq) hU), .inl (chartImage_graphModel_subset he hq)]
  · rintro (hq | hq)
    · obtain ⟨σ, rfl⟩ := mem_memberSet_loopFamily.1 hq
      have hd := startPos_sub_finishPos σ
      by_cases h1 : |startPos σ| < 1
      · obtain ⟨hs1, hs2⟩ := abs_lt.1 h1
        obtain ⟨ha, hc⟩ := abs_arcs_of_lt_one h1
        obtain ⟨hbox, heq⟩ := runPoint_start he (σ := σ) (by linarith) ha hc
        exact .inr ⟨_, ⟨(mem_graphModel_iff he).2 ⟨_, _, rfl, _, .inl ⟨rfl, rfl⟩⟩, hbox⟩,
          heq.symm⟩
      by_cases h2 : |finishPos σ| < 1
      · obtain ⟨hf1, hf2⟩ := abs_lt.1 h2
        obtain ⟨hc, ha⟩ := abs_arcs_of_lt_one h2
        obtain ⟨hbox, heq⟩ := runPoint_finish he (σ := σ) (by linarith) ha hc
        exact .inr ⟨_, ⟨(mem_graphModel_iff he).2 ⟨_, _, rfl, _, .inr ⟨rfl, rfl⟩⟩, hbox⟩,
          heq.symm⟩
      exact .inl (runPoint_outside he (not_lt.1 h1) (not_lt.1 h2))
    · exact .inl ⟨.inr (.inl hq), lineSet_notMem_loopBox hX hq⟩

end Canon.Skein.Encircling
