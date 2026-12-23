import Canon.Other.Proofs.Lemmas.Skein.LineKink.Models
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Deforming the kink and its smoothings

In the coordinates of a window the smoothing into one line straightens with vertical framing, the
smoothing into a line and an oval becomes the axis and a round circle, and the kink becomes the
axis with a framing that makes one full turn.
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology Manifold

namespace Canon.Skein.LineKink

lemma smoothTransition_mem (s : ℝ) : smoothTransition s ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The point of the window with the coordinates `(u, w, z)` of the crossing. -/
def boxPt (u w z : ℝ) : Space := !₂[(u - 3) / 32, w / 32, z]

@[simp] lemma boxPt_zero (u w z : ℝ) : boxPt u w z 0 = (u - 3) / 32 := rfl

@[simp] lemma boxPt_one (u w z : ℝ) : boxPt u w z 1 = w / 32 := rfl

@[simp] lemma boxPt_two (u w z : ℝ) : boxPt u w z 2 = z := rfl

lemma boxPt_eq_iff {u w z u' w' z' : ℝ} :
    boxPt u w z = boxPt u' w' z' ↔ u = u' ∧ w = w' ∧ z = z' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have h0 := congrArg (fun p : Space => p 0) h
  have h1 := congrArg (fun p : Space => p 1) h
  have h2 := congrArg (fun p : Space => p 2) h
  simp at h0 h1 h2
  exact ⟨by linarith, by linarith, h2⟩

lemma boxPt_axis (σ : ℝ) : boxPt 3 (32 * σ) 0 = axis σ := by
  ext i; fin_cases i <;> simp [boxPt, axis]

lemma contDiff_boxPt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {u w z : P → ℝ}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ fun p => boxPt (u p) (w p) (z p) :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop

lemma hasDerivAt_of_coords {γ : ℝ → Space} {d : Space} {t : ℝ}
    (h : ∀ j, HasDerivAt (fun x => γ x j) (d j) t) : HasDerivAt γ d t :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAtFilter_pi.2 h) :)

lemma hasDerivAt_boxPt {u w z : ℝ → ℝ} {u' w' z' t : ℝ} (hu : HasDerivAt u u' t)
    (hw : HasDerivAt w w' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun x => boxPt (u x) (w x) (z x)) (!₂[u' / 32, w' / 32, z'] : Space) t := by
  refine hasDerivAt_of_coords fun j => ?_
  fin_cases j
  · simpa using (hu.sub_const 3).div_const 32
  · simpa using hw.div_const 32
  · simpa using hz

lemma linearIndependent_vertical {v : Space} (h : v 0 ≠ 0 ∨ v 1 ≠ 0) :
    LinearIndependent ℝ ![v, vertical] := by
  rw [LinearIndependent.pair_iff]
  intro a b e
  have e0 := congrArg (fun p : Space => p 0) e
  have e1 := congrArg (fun p : Space => p 1) e
  have e2 := congrArg (fun p : Space => p 2) e
  simp [vertical] at e0 e1 e2
  obtain rfl : a = 0 := by rcases h with h | h <;> simp_all
  simpa using e2

/-- The vector at `a` towards the first axis and at `b` along the normal of the axis that is
orthogonal to it and to `v`. -/
def carried (a b : ℝ) (v : Space) : Space := !₂[a, -(b * v 2), b * v 1]

lemma linearIndependent_carried {a b : ℝ} {v : Space} (hab : a ≠ 0 ∨ b ≠ 0)
    (hv : v 1 ≠ 0 ∨ v 2 ≠ 0) : LinearIndependent ℝ ![v, carried a b v] := by
  rw [LinearIndependent.pair_iff]
  intro c d e
  have e0 := congrArg (fun p : Space => p 0) e
  have e1 := congrArg (fun p : Space => p 1) e
  have e2 := congrArg (fun p : Space => p 2) e
  simp [carried] at e0 e1 e2
  have hpos : 0 < v 1 ^ 2 + v 2 ^ 2 := by
    rcases hv with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 1), sq_nonneg (v 2)]
  obtain rfl : c = 0 := by
    have : c * (v 1 ^ 2 + v 2 ^ 2) = 0 := by linear_combination v 1 * e1 + v 2 * e2
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  refine ⟨rfl, ?_⟩
  by_contra hd
  simp [hd] at e0 e1 e2
  rcases hv with h | h
  · exact hab.elim (fun ha => ha e0) fun hb => hb (e2.resolve_right h)
  · exact hab.elim (fun ha => ha e0) fun hb => hb (e1.resolve_right h)

lemma neg_twelve_le_kinkU (τ : ℝ) : -12 ≤ kinkU τ := by
  rw [← kinkU_abs]
  have h := strictMonoOn_kinkP.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 (abs_nonneg τ))
    (abs_nonneg τ)
  rw [kinkP_of_cos_nonneg (by simp) (by norm_num)] at h
  norm_num at h
  rw [kinkU]
  rcases le_or_gt (kinkP |τ|) 3 with h3 | h3
  · exact (stop_of_le (show (-12 : ℝ) ≤ 2 by norm_num)).ge.trans
      (strictMonoOn_stop.monotoneOn (mem_Iic.2 (by norm_num)) h3 h)
  · rw [stop_of_ge h3.le]; norm_num

lemma abs_kinkU_sub_lt (τ : ℝ) : |kinkU τ - 3| < 32 := by
  have h1 := neg_twelve_le_kinkU τ
  have h2 := stop_le_three (kinkP τ)
  rw [← kinkU] at h2
  exact abs_lt.2 ⟨by linarith, by linarith⟩

lemma abs_mix_lt {s a b c : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ha : |a| < c) (hb : |b| < c) :
    |(1 - s) * a + s * b| < c :=
  abs_lt.2 ((convex_Ioo (-c) c) (abs_lt.1 ha) (abs_lt.1 hb) (sub_nonneg.2 hs.2) hs.1
    (sub_add_cancel 1 s))

lemma abs_kinkW_le {τ : ℝ} (h : |τ| ≤ 16) : |kinkW τ| ≤ 16 := by
  refine abs_le.2 ((convex_Icc (-16 : ℝ) 16) (x := 4 * sin τ) (y := -τ)
    ⟨by linarith [neg_one_le_sin τ], by linarith [sin_le_one τ]⟩
    ⟨by linarith [(abs_le.1 h).2], by linarith [(abs_le.1 h).1]⟩
    (sub_nonneg.2 (smoothTransition.le_one _)) (smoothTransition.nonneg _) (sub_add_cancel 1 _))

lemma abs_smoothedW_lt {τ : ℝ} (h : |τ| ≤ 16) : |smoothedW τ| < 32 := by
  have hw := abs_kinkW_le h
  have hb : bend (kinkU τ ^ 2) ≤ 1 / 16 :=
    div_le_div_of_nonneg_right (smoothTransition.le_one _) (by norm_num)
  have ho : origin τ ≤ 1 := sub_le_self _ (smoothTransition.nonneg _)
  have hq : √(kinkW τ ^ 2 + 4 * bend (kinkU τ ^ 2) + origin τ) < 32 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [sq_abs (kinkW τ), abs_nonneg (kinkW τ)]
  have hsg : |signum τ| ≤ 1 := abs_le.2
    ⟨by unfold signum; linarith [smoothTransition.nonneg τ, smoothTransition.le_one (-τ)],
      by unfold signum; linarith [smoothTransition.nonneg (-τ), smoothTransition.le_one τ]⟩
  refine abs_mix_lt (smoothTransition_mem _) (by linarith) ?_
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc _ ≤ 1 * √(kinkW τ ^ 2 + 4 * bend (kinkU τ ^ 2) + origin τ) :=
        mul_le_mul_of_nonneg_right hsg (Real.sqrt_nonneg _)
    _ < 32 := by linarith

lemma hasDerivAt_scale {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c σ : ℝ) :
    HasDerivAt (fun x => f (c * x)) (c * deriv f (c * σ)) σ := by
  have := (hf.differentiable (by simp) (c * σ)).hasDerivAt.comp σ ((hasDerivAt_id σ).const_mul c)
  simpa [mul_comm, Function.comp_def] using this

lemma hasDerivAt_mix {f g : ℝ → ℝ} {f' g' t : ℝ} (s : ℝ) (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x => (1 - s) * f x + s * g x) ((1 - s) * f' + s * g') t :=
  (hf.const_mul _).add (hg.const_mul _)

lemma le_sq_of_half_le {σ : ℝ} (h : 1 / 2 ≤ |σ|) : 256 ≤ (32 * σ) ^ 2 ∧ 256 ≤ (-32 * σ) ^ 2 := by
  have : 1 / 4 ≤ σ ^ 2 := by nlinarith [sq_abs σ]
  constructor <;> nlinarith

/-- The criterion for a family given in the coordinates of the crossing. -/
lemma isLocalFamily_boxPt {U W Z : ℝ × ℝ → ℝ} {F : ℝ × ℝ → Space} (hU : ContDiff ℝ ∞ U)
    (hW : ContDiff ℝ ∞ W) (hZ : ContDiff ℝ ∞ Z) (hF : ContDiff ℝ ∞ F)
    (hstd : ∀ s σ, 1 / 2 ≤ |σ| → U (s, σ) = 3 ∧ W (s, σ) = 32 * σ ∧ Z (s, σ) = 0 ∧
      F (s, σ) = vertical)
    (hbox : ∀ s σ, |σ| ≤ 1 / 2 → |U (s, σ) - 3| < 32 ∧ |W (s, σ)| < 32 ∧ |Z (s, σ)| < 1)
    (hinj : ∀ s a b, U (s, a) = U (s, b) → W (s, a) = W (s, b) → Z (s, a) = Z (s, b) → a = b)
    (hli : ∀ s σ, ∃ v, HasDerivAt (fun x => boxPt (U (s, x)) (W (s, x)) (Z (s, x))) v σ ∧
      LinearIndependent ℝ ![v, F (s, σ)]) :
    IsLocalFamily fun p => (boxPt (U p) (W p) (Z p), F p) where
  smooth := (contDiff_boxPt hU hW hZ).prodMk hF
  standard s σ h := by
    obtain ⟨h1, h2, h3, h4⟩ := hstd s σ h
    simp [h1, h2, h3, h4, boxPt_axis]
  mem_box s σ h := by
    obtain ⟨h1, h2, h3⟩ := hbox s σ h
    intro i
    fin_cases i
    · simpa [abs_div, div_lt_one] using h1
    · simpa [abs_div, div_lt_one] using h2
    · simpa using h3
  injective s a b e := by
    obtain ⟨h1, h2, h3⟩ := boxPt_eq_iff.1 e
    exact hinj s a b h1 h2 h3
  independent s σ := by
    obtain ⟨v, hv, h⟩ := hli s σ
    exact hv.deriv ▸ h

/-- The kink, raised to the slanted height as `s` runs from `0` to `1`. -/
def kinkRaise (p : ℝ × ℝ) : Space × Space :=
  (boxPt (kinkU (-32 * p.2)) (kinkW (-32 * p.2))
    ((1 - smoothTransition p.1) * kinkZ (-32 * p.2) + smoothTransition p.1 * slant (-32 * p.2)),
        vertical)

lemma contDiff_scaled {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => f (c * p.2) :=
  hf.comp (contDiff_const.mul contDiff_snd)

lemma contDiff_step : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
  smoothTransition.contDiff.comp contDiff_fst

lemma contDiff_mixed {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - smoothTransition p.1) * f p + smoothTransition p.1 * g p :=
  ((contDiff_const.sub contDiff_step).mul hf).add (contDiff_step.mul hg)

lemma kinkZ_of_le_sq {τ : ℝ} (h : 15 ≤ τ ^ 2) : kinkZ τ = 0 :=
  kinkZ_of_bend (by rw [kinkU_of_le_sq h]; exact bend_eq_zero (by norm_num))

theorem isLocalFamily_kinkRaise : IsLocalFamily kinkRaise := by
  refine isLocalFamily_boxPt (contDiff_scaled contDiff_kinkU _) (contDiff_scaled contDiff_kinkW _)
    (contDiff_mixed (contDiff_scaled contDiff_kinkZ _) (contDiff_scaled contDiff_slant _))
    contDiff_const (fun s σ h => ?_) (fun s σ h => ⟨abs_kinkU_sub_lt _, ?_, ?_⟩)
    (fun s a b hu hw hz => ?_) fun s σ => ?_
  · obtain ⟨-, h2⟩ := le_sq_of_half_le h
    refine ⟨kinkU_of_le_sq (by linarith), ?_, ?_, rfl⟩
    · rw [kinkW_of_le_sq (by linarith)]; ring
    · rw [kinkZ_of_le_sq (by linarith), slant_of_le_sq (by linarith)]; ring
  · refine (abs_kinkW_le ?_).trans_lt (by norm_num)
    rw [abs_mul]; norm_num; linarith
  · exact abs_mix_lt (smoothTransition_mem s) (abs_kinkZ_lt _)
      ((abs_slant_le _).trans_lt (by norm_num))
  · linarith [kink_raise_injective (smoothTransition_mem s) hu hw hz]
  · refine ⟨_, hasDerivAt_boxPt (hasDerivAt_scale contDiff_kinkU (-32) σ)
      (hasDerivAt_scale contDiff_kinkW (-32) σ) (hasDerivAt_mix (smoothTransition s)
        (hasDerivAt_scale contDiff_kinkZ (-32) σ) (hasDerivAt_scale contDiff_slant (-32) σ)),
      linearIndependent_vertical ?_⟩
    simpa using deriv_kink_ne_zero (-32 * σ)

/-- The velocity of the slanted kink in the coordinates of the window. -/
def slantVel (σ : ℝ) : Space :=
  !₂[-deriv kinkU (-32 * σ), -deriv kinkW (-32 * σ), -32 * deriv slant (-32 * σ)]

lemma slantVel_eq {σ : ℝ} (h : 1 / 2 ≤ |σ|) : slantVel σ = !₂[(0 : ℝ), 1, 0] := by
  obtain ⟨-, h2⟩ := le_sq_of_half_le h
  have ho : IsOpen {y : ℝ | 30 < y ^ 2} := isOpen_lt continuous_const (by fun_prop)
  have hm : ∀ᶠ y in 𝓝 (-32 * σ), 30 < y ^ 2 := ho.mem_nhds (show (30 : ℝ) < _ by linarith)
  have e1 : kinkU =ᶠ[𝓝 (-32 * σ)] fun _ => 3 := hm.mono fun y hy => kinkU_of_le_sq (by linarith)
  have e2 : kinkW =ᶠ[𝓝 (-32 * σ)] fun y => -y := hm.mono fun y hy => kinkW_of_le_sq (by linarith)
  have e3 : slant =ᶠ[𝓝 (-32 * σ)] fun _ => 0 := hm.mono fun y hy => slant_of_le_sq (by linarith)
  ext i
  fin_cases i <;> simp [slantVel]
  · simpa using e1.deriv_eq
  · simpa [deriv_neg'] using congrArg Neg.neg e2.deriv_eq
  · simpa using e3.deriv_eq

lemma contDiff_slantVel : ContDiff ℝ ∞ slantVel := by
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun σ : ℝ => deriv f (-32 * σ) :=
    fun hf => ((contDiff_infty_iff_deriv.mp hf).2).comp (contDiff_const.mul contDiff_id)
  exact contDiff_euclidean.2 fun j => by
    fin_cases j
    exacts [(hd contDiff_kinkU).neg, (hd contDiff_kinkW).neg,
      contDiff_const.mul (hd contDiff_slant)]

lemma slantVel_normal (σ : ℝ) : 0 < slantVel σ 1 ^ 2 + slantVel σ 2 ^ 2 := by
  rcases deriv_mixW_ne_zero_or (s := 0) (by simp) (-32 * σ) with h | h
  · have : slantVel σ 1 ≠ 0 := by simp [slantVel]; intro e; simp [e] at h
    nlinarith [sq_pos_of_ne_zero this, sq_nonneg (slantVel σ 2)]
  · have : slantVel σ 2 = 2 := by
      show -32 * deriv slant (-32 * σ) = 2
      rw [h]; norm_num
    rw [this]; nlinarith [sq_nonneg (slantVel σ 1)]

/-- The coefficient of the vertical framing along the first axis, modulo the velocity. -/
def coefFirst (σ : ℝ) : ℝ :=
  -(slantVel σ 0 * slantVel σ 2) / (slantVel σ 1 ^ 2 + slantVel σ 2 ^ 2)

/-- The coefficient of the vertical framing along the other normal, modulo the velocity. -/
def coefNormal (σ : ℝ) : ℝ := slantVel σ 1 / (slantVel σ 1 ^ 2 + slantVel σ 2 ^ 2)

/-- The coefficient of the velocity in the vertical vector. -/
def coefVelocity (σ : ℝ) : ℝ := slantVel σ 2 / (slantVel σ 1 ^ 2 + slantVel σ 2 ^ 2)

lemma contDiff_coef :
    ContDiff ℝ ∞ coefFirst ∧ ContDiff ℝ ∞ coefNormal ∧ ContDiff ℝ ∞ coefVelocity := by
  have h := contDiff_euclidean.1 contDiff_slantVel
  have hd := ((h 1).pow 2).add ((h 2).pow 2)
  have hne : ∀ σ, slantVel σ 1 ^ 2 + slantVel σ 2 ^ 2 ≠ 0 := fun σ => (slantVel_normal σ).ne'
  exact ⟨(((h 0).mul (h 2)).neg).div hd hne, (h 1).div hd hne, (h 2).div hd hne⟩

lemma coef_eq {σ : ℝ} (h : 1 / 2 ≤ |σ|) :
    coefFirst σ = 0 ∧ coefNormal σ = 1 ∧ coefVelocity σ = 0 := by
  simp [coefFirst, coefNormal, coefVelocity, slantVel_eq h]

lemma coef_ne_zero (σ : ℝ) : coefFirst σ ≠ 0 ∨ coefNormal σ ≠ 0 := by
  have hd := slantVel_normal σ
  by_cases h1 : slantVel σ 1 = 0
  · refine .inl (div_ne_zero (neg_ne_zero.2 (mul_ne_zero ?_ ?_)) hd.ne')
    · rcases deriv_kink_ne_zero (-32 * σ) with h | h
      · simpa [slantVel] using h
      · exact absurd (by simpa [slantVel] using h1) h
    · intro h2; simp [h1, h2] at hd
  · exact .inr (div_ne_zero h1 hd.ne')

lemma vertical_eq (σ : ℝ) :
    vertical - coefVelocity σ • slantVel σ =
      carried (coefFirst σ) (coefNormal σ) (slantVel σ) := by
  have hd := (slantVel_normal σ).ne'
  ext i
  fin_cases i <;> simp [carried, vertical, coefFirst, coefNormal, coefVelocity] <;> field_simp
  all_goals ring

lemma hasDerivAt_slantKink (σ : ℝ) :
    HasDerivAt (fun x => boxPt (kinkU (-32 * x)) (kinkW (-32 * x)) (slant (-32 * x)))
      (slantVel σ) σ := by
  refine (hasDerivAt_boxPt (hasDerivAt_scale contDiff_kinkU (-32) σ)
    (hasDerivAt_scale contDiff_kinkW (-32) σ)
        (hasDerivAt_scale contDiff_slant (-32) σ)).congr_deriv ?_
  ext i; fin_cases i <;> simp [slantVel] <;> ring

/-- The vertical framing of the slanted kink, made normal to the velocity. -/
def kinkTurn (p : ℝ × ℝ) : Space × Space :=
  (boxPt (kinkU (-32 * p.2)) (kinkW (-32 * p.2)) (slant (-32 * p.2)),
    vertical - (smoothTransition p.1 * coefVelocity p.2) • slantVel p.2)

theorem isLocalFamily_kinkTurn : IsLocalFamily kinkTurn := by
  refine isLocalFamily_boxPt (contDiff_scaled contDiff_kinkU _) (contDiff_scaled contDiff_kinkW _)
    (contDiff_scaled contDiff_slant _)
    (contDiff_const.sub ((contDiff_step.mul (contDiff_coef.2.2.comp contDiff_snd)).smul
      (contDiff_slantVel.comp contDiff_snd))) (fun s σ h => ?_)
    (fun s σ h => ⟨abs_kinkU_sub_lt _, ?_, (abs_slant_le _).trans_lt (by norm_num)⟩)
    (fun s a b hu hw hz => ?_) fun s σ => ⟨_, hasDerivAt_slantKink σ, ?_⟩
  · obtain ⟨-, h2⟩ := le_sq_of_half_le h
    refine ⟨kinkU_of_le_sq (by linarith), ?_, slant_of_le_sq (by linarith), ?_⟩
    · rw [kinkW_of_le_sq (by linarith)]; ring
    · simp [(coef_eq h).2.2]
  · refine (abs_kinkW_le ?_).trans_lt (by norm_num)
    rw [abs_mul]; norm_num; linarith
  · linarith [kink_raise_injective (s := 1) (by simp) hu hw (by simpa using hz)]
  · have h := linearIndependent_vertical (v := slantVel σ)
      (by simpa [slantVel] using deriv_kink_ne_zero (-32 * σ))
    rw [LinearIndependent.pair_iff] at h ⊢
    intro a b e
    obtain ⟨ha, rfl⟩ := h (a - b * (smoothTransition s * coefVelocity σ)) b (by
      rw [← e, smul_sub, smul_smul, sub_smul]; abel)
    exact ⟨by simpa using ha, rfl⟩

/-- The velocity of the kink while its coordinate `w` is straightened. -/
def straightenVel (s σ : ℝ) : Space :=
  !₂[slantVel σ 0, (1 - smoothTransition s) * slantVel σ 1 + smoothTransition s * 1, slantVel σ 2]

/-- The slanted kink with its coordinate `w` straightened, carrying its framing. -/
def kinkStraighten (p : ℝ × ℝ) : Space × Space :=
  (boxPt (kinkU (-32 * p.2)) ((1 - smoothTransition p.1) * kinkW (-32 * p.2) +
      smoothTransition p.1 * (32 * p.2))
      (slant (-32 * p.2)),
    carried (coefFirst p.2) (coefNormal p.2) (straightenVel p.1 p.2))

theorem isLocalFamily_kinkStraighten : IsLocalFamily kinkStraighten := by
  refine isLocalFamily_boxPt (contDiff_scaled contDiff_kinkU _)
    (contDiff_mixed (contDiff_scaled contDiff_kinkW _) (contDiff_const.mul contDiff_snd))
    (contDiff_scaled contDiff_slant _) ?_ (fun s σ h => ?_)
    (fun s σ h => ⟨abs_kinkU_sub_lt _, ?_, (abs_slant_le _).trans_lt (by norm_num)⟩)
    (fun s a b hu hw hz => ?_) fun s σ => ⟨straightenVel s σ, ?_, linearIndependent_carried
      (coef_ne_zero σ) ?_⟩
  · have hv := contDiff_euclidean.1 contDiff_slantVel
    have h0 := (hv 0).comp (contDiff_snd (E := ℝ) (F := ℝ))
    have h1 := (hv 1).comp (contDiff_snd (E := ℝ) (F := ℝ))
    have h2 := (hv 2).comp (contDiff_snd (E := ℝ) (F := ℝ))
    have ha := contDiff_coef.1.comp (contDiff_snd (E := ℝ) (F := ℝ))
    have hb := contDiff_coef.2.1.comp (contDiff_snd (E := ℝ) (F := ℝ))
    have hw := contDiff_mixed h1 contDiff_const (g := fun _ => (1 : ℝ))
    exact contDiff_euclidean.2 fun j => by
      fin_cases j
      · exact ha
      · simpa [carried, straightenVel] using! (hb.mul h2).neg
      · simpa [carried, straightenVel] using! hb.mul hw
  · obtain ⟨-, h2⟩ := le_sq_of_half_le h
    refine ⟨kinkU_of_le_sq (by linarith), ?_, slant_of_le_sq (by linarith), ?_⟩
    · rw [kinkW_of_le_sq (by linarith)]; ring
    · obtain ⟨ha, hb, -⟩ := coef_eq h
      ext i; fin_cases i <;> simp [carried, straightenVel, slantVel_eq h, ha, hb, vertical]
  · refine abs_mix_lt (smoothTransition_mem s) ((abs_kinkW_le ?_).trans_lt (by norm_num)) ?_ <;>
      (rw [abs_mul]; norm_num; linarith)
  · linarith [kink_straighten_injective (smoothTransition_mem s) hu (by linarith) hz]
  · refine (hasDerivAt_boxPt (hasDerivAt_scale contDiff_kinkU (-32) σ)
      (hasDerivAt_mix (smoothTransition s) (hasDerivAt_scale contDiff_kinkW (-32) σ)
        ((hasDerivAt_id' σ).const_mul 32)) (hasDerivAt_scale contDiff_slant (-32) σ)).congr_deriv ?_
    ext i; fin_cases i <;> simp [slantVel, straightenVel] <;> ring
  · simp only [straightenVel, slantVel]
    rcases deriv_mixW_ne_zero_or (smoothTransition_mem s) (-32 * σ) with h | h
    · refine .inl (ne_of_gt ?_)
      simp only [neg_mul] at h ⊢
      simp
      linarith
    · refine .inr ?_
      simp only [neg_mul] at h ⊢
      simp [h]

/-- The straightened kink pushed onto the axis, carrying its framing. -/
def kinkFlatten (p : ℝ × ℝ) : Space × Space :=
  (boxPt ((1 - smoothTransition p.1) * kinkU (-32 * p.2) + smoothTransition p.1 * 3) (32 * p.2)
      ((1 - smoothTransition p.1) * slant (-32 * p.2) + smoothTransition p.1 * 0),
    carried (coefFirst p.2) (coefNormal p.2)
      !₂[(1 - smoothTransition p.1) * slantVel p.2 0, 1,
          (1 - smoothTransition p.1) * slantVel p.2 2])

theorem isLocalFamily_kinkFlatten : IsLocalFamily kinkFlatten := by
  refine isLocalFamily_boxPt (contDiff_mixed (contDiff_scaled contDiff_kinkU _) contDiff_const)
    (contDiff_const.mul contDiff_snd)
    (contDiff_mixed (contDiff_scaled contDiff_slant _) contDiff_const) ?_ (fun s σ h => ?_)
    (fun s σ h => ⟨?_, ?_, ?_⟩) (fun s a b hu hw hz => by linarith) fun s σ =>
    ⟨!₂[(1 - smoothTransition s) * slantVel σ 0, 1, (1 - smoothTransition s) * slantVel σ 2], ?_,
      linearIndependent_carried (coef_ne_zero σ) (.inl (by simp))⟩
  · have hv := contDiff_euclidean.1 contDiff_slantVel
    have h2 := (hv 2).comp (contDiff_snd (E := ℝ) (F := ℝ))
    have ha := contDiff_coef.1.comp (contDiff_snd (E := ℝ) (F := ℝ))
    have hb := contDiff_coef.2.1.comp (contDiff_snd (E := ℝ) (F := ℝ))
    exact contDiff_euclidean.2 fun j => by
      fin_cases j
      · exact ha
      · simpa [carried] using! (hb.mul ((contDiff_const.sub contDiff_step).mul h2)).neg
      · simpa [carried] using! hb
  · obtain ⟨-, h2⟩ := le_sq_of_half_le h
    refine ⟨?_, rfl, ?_, ?_⟩
    · rw [kinkU_of_le_sq (by linarith)]; ring
    · rw [slant_of_le_sq (by linarith)]; ring
    · obtain ⟨ha, hb, -⟩ := coef_eq h
      ext i; fin_cases i <;> simp [carried, slantVel_eq h, ha, hb, vertical]
  · rw [show (1 - smoothTransition s) * kinkU (-32 * σ) + smoothTransition s * 3 - 3 =
      (1 - smoothTransition s) * (kinkU (-32 * σ) - 3) + smoothTransition s * 0 by ring]
    exact abs_mix_lt (smoothTransition_mem s) (abs_kinkU_sub_lt _) (by norm_num)
  · rw [abs_mul]; norm_num; linarith
  · exact abs_mix_lt (smoothTransition_mem s) ((abs_slant_le _).trans_lt (by norm_num))
      (by norm_num)
  · refine (hasDerivAt_boxPt (hasDerivAt_mix (smoothTransition s)
      (hasDerivAt_scale contDiff_kinkU (-32) σ)
      (hasDerivAt_const σ 3)) ((hasDerivAt_id' σ).const_mul 32) (hasDerivAt_mix (smoothTransition s)
        (hasDerivAt_scale contDiff_slant (-32) σ) (hasDerivAt_const σ 0))).congr_deriv ?_
    ext i; fin_cases i <;> simp [slantVel]
    ring

/-- The axis with a framing that turns by the angle `θ`. -/
def twistFrame (θ : ℝ) : Space := !₂[sin θ, 0, cos θ]

/-- The angle of one full turn, at half of it only at the middle. -/
def oneTurn (σ : ℝ) : ℝ := π * (1 + signum (2 * σ))

lemma contDiff_oneTurn : ContDiff ℝ ∞ oneTurn := by
  have := contDiff_signum
  unfold oneTurn; fun_prop

lemma oneTurn_of_ge {σ : ℝ} (h : 1 / 2 ≤ σ) : oneTurn σ = 2 * π := by
  rw [oneTurn, signum_of_one_le (by linarith)]; ring

lemma oneTurn_of_le {σ : ℝ} (h : σ ≤ -(1 / 2)) : oneTurn σ = 0 := by
  rw [oneTurn, ← neg_neg (2 * σ), signum_neg, signum_of_one_le (by linarith)]; ring

lemma twistFrame_oneTurn {σ : ℝ} (h : 1 / 2 ≤ |σ|) : twistFrame (oneTurn σ) = vertical := by
  rcases le_abs'.1 h with h | h
  · ext i; fin_cases i <;> simp [twistFrame, oneTurn_of_le h, vertical]
  · ext i; fin_cases i <;> simp [twistFrame, oneTurn_of_ge h, vertical]

/-- The carried framing on the axis, turned into one full turn. -/
def turnFrame (p : ℝ × ℝ) : Space × Space :=
  (boxPt 3 (32 * p.2) 0, (1 - smoothTransition p.1) •
      (!₂[coefFirst p.2, 0, coefNormal p.2] : Space) +
    smoothTransition p.1 • twistFrame (oneTurn p.2))

lemma signum_le_one (τ : ℝ) : signum τ ≤ 1 := by
  unfold signum
  linarith [smoothTransition.le_one τ, smoothTransition.nonneg (-τ)]

lemma not_antipodal (σ : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) * coefFirst σ + s * sin (oneTurn σ) ≠ 0 ∨
      (1 - s) * coefNormal σ + s * cos (oneTurn σ) ≠ 0 := by
  by_contra! hn
  obtain ⟨e1, e2⟩ := hn
  rcases hs.1.eq_or_lt with rfl | h0
  · simp at e1 e2
    rcases coef_ne_zero σ with h | h
    exacts [h e1, h e2]
  rcases hs.2.eq_or_lt with rfl | h1
  · simp at e1 e2
    simpa [e1, e2] using sin_sq_add_cos_sq (oneTurn σ)
  have hd := slantVel_normal σ
  have hprod : ∀ τ, deriv kinkU τ * deriv slant τ = deriv kinkU τ * -(1 / 16) := fun τ => by
    rcases lt_or_ge (τ ^ 2) 25 with h | h
    · have e : slant =ᶠ[𝓝 τ] fun y => -y / 16 := by
        filter_upwards [(continuous_pow 2).continuousAt.eventually_lt_const h] with y hy
        exact slant_of_sq_le hy.le
      rw [e.deriv_eq, ((hasDerivAt_neg' τ).div_const 16).deriv]
      norm_num
    · have e : kinkU =ᶠ[𝓝 τ] fun _ => 3 :=
        ((continuous_pow 2).continuousAt.eventually_const_lt
            (show (20 : ℝ) < τ ^ 2 by linarith)).mono
          fun y hy => kinkU_of_le_sq (by linarith [hy])
      simp [e.deriv_eq]
  have hnum : -(slantVel σ 0 * slantVel σ 2) = 2 * deriv kinkU (-32 * σ) := by
    have := hprod (-32 * σ)
    simp [slantVel] at this ⊢
    linarith
  -- the two first coefficients are on the same side
  have hσ : σ * coefFirst σ ≤ 0 := by
    have := mul_deriv_kinkU_nonneg (-32 * σ)
    rw [coefFirst, hnum, mul_div_assoc']
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  have hlo : -1 ≤ signum (2 * σ) := by
    have := signum_le_one (-(2 * σ)); rw [signum_neg] at this; linarith
  have hhi := signum_le_one (2 * σ)
  have hπ := pi_pos
  rcases lt_trichotomy σ 0 with hσ0 | rfl | hσ0
  · have hsg : signum (2 * σ) < 0 := by
      have := signum_pos (show 0 < -(2 * σ) by linarith)
      rw [signum_neg] at this; linarith
    have hsin : 0 ≤ sin (oneTurn σ) :=
      sin_nonneg_of_nonneg_of_le_pi (by unfold oneTurn; nlinarith) (by unfold oneTurn; nlinarith)
    have ha : 0 ≤ coefFirst σ := by nlinarith
    have ha0 : coefFirst σ = 0 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1.le) ha, mul_nonneg h0.le hsin]
    have hs0 : sin (oneTurn σ) = 0 := by simpa [ha0, h0.ne'] using e1
    have hθ : oneTurn σ = 0 := by
      refine (sin_eq_zero_iff_of_lt_of_lt ?_ ?_).1 hs0 <;> unfold oneTurn <;> nlinarith
    rw [hθ, cos_zero] at e2
    exact normal_pos ha0 hσ0.ne e2 h0 h1
  · have e : coefNormal 0 < 0 := by
      refine div_neg_of_neg_of_pos ?_ hd
      simp [slantVel, deriv_kinkW_zero]
    have : oneTurn 0 = π := by simp [oneTurn, signum]
    rw [this, cos_pi] at e2
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 h1) e]
  · have hsg : 0 < signum (2 * σ) := signum_pos (by linarith)
    have hsin : sin (oneTurn σ) ≤ 0 := by
      rw [← sin_sub_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by unfold oneTurn; nlinarith)
        (by unfold oneTurn; nlinarith)
    have ha : coefFirst σ ≤ 0 := by nlinarith
    have ha0 : coefFirst σ = 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1.le) ha,
        mul_nonpos_of_nonneg_of_nonpos h0.le hsin]
    have hs0 : sin (oneTurn σ) = 0 := by simpa [ha0, h0.ne'] using e1
    have hθ : oneTurn σ - 2 * π = 0 := by
      refine (sin_eq_zero_iff_of_lt_of_lt ?_ ?_).1 (by rw [sin_sub_two_pi, hs0]) <;>
        unfold oneTurn <;> nlinarith
    rw [← cos_sub_two_pi, hθ, cos_zero] at e2
    exact normal_pos ha0 hσ0.ne' e2 h0 h1
where
  /-- Off the middle the normal coefficient is positive where the first one vanishes. -/
  normal_pos {σ s : ℝ} (ha : coefFirst σ = 0) (hσ : σ ≠ 0)
      (e : (1 - s) * coefNormal σ + s * 1 = 0) (h0 : 0 < s) (h1 : s < 1) : False := by
    have hd := slantVel_normal σ
    have hne : -32 * σ ≠ 0 := mul_ne_zero (by norm_num) hσ
    have hU : deriv kinkU (-32 * σ) = 0 ∨ deriv slant (-32 * σ) = 0 := by
      rw [coefFirst, div_eq_zero_iff, or_iff_left hd.ne', neg_eq_zero] at ha
      simpa [slantVel, neg_mul] using ha
    have hW : deriv kinkW (-32 * σ) < 0 := by
      refine deriv_kinkW_neg_of_abs ?_
      by_cases h5 : (-32 * σ) ^ 2 < 25
      · have hsl : deriv slant (-32 * σ) ≠ 0 := by
          have e : slant =ᶠ[𝓝 (-32 * σ)] fun y => -y / 16 := by
            filter_upwards [(continuous_pow 2).continuousAt.eventually_lt_const h5] with y hy
            exact slant_of_sq_le hy.le
          rw [e.deriv_eq, ((hasDerivAt_neg' _).div_const 16).deriv]
          norm_num
        have hP := (eq_zero_or_stopped (hU.resolve_right hsl)).resolve_left hne
        linarith [pi_lt_abs_of_three_le hP, pi_pos]
      · have : 5 ≤ |(-32 * σ)| := by nlinarith [sq_abs (-32 * σ), abs_nonneg (-32 * σ)]
        linarith [pi_lt_d2]
    have hb : 0 < coefNormal σ := div_pos (by simp [slantVel] at hW ⊢; linarith) hd
    nlinarith [mul_pos (sub_pos.2 h1) hb]

theorem isLocalFamily_turnFrame : IsLocalFamily turnFrame := by
  refine isLocalFamily_boxPt contDiff_const (contDiff_const.mul contDiff_snd) contDiff_const ?_
    (fun s σ h => ⟨rfl, rfl, rfl, ?_⟩) (fun s σ h => ⟨by norm_num, ?_, by norm_num⟩)
    (fun s a b _ hw _ => by linarith) fun s σ => ⟨_, hasDerivAt_boxPt (hasDerivAt_const σ 3)
      ((hasDerivAt_id' σ).const_mul 32) (hasDerivAt_const σ 0), ?_⟩
  · have ha := contDiff_coef.1.comp (contDiff_snd (E := ℝ) (F := ℝ))
    have hb := contDiff_coef.2.1.comp (contDiff_snd (E := ℝ) (F := ℝ))
    have ht := contDiff_oneTurn.comp (contDiff_snd (E := ℝ) (F := ℝ))
    refine ((contDiff_const.sub contDiff_step).smul ?_).add (contDiff_step.smul ?_)
    · exact contDiff_euclidean.2 fun j => by
        fin_cases j
        · exact ha
        · simpa using contDiff_const
        · exact hb
    · exact contDiff_euclidean.2 fun j => by
        fin_cases j
        · simpa [twistFrame] using! ht.sin
        · simpa [twistFrame] using! contDiff_const
        · simpa [twistFrame] using! ht.cos
  · obtain ⟨ha, hb, -⟩ := coef_eq h
    simp only [twistFrame_oneTurn h, ha, hb]
    ext i; fin_cases i <;> simp [vertical]
  · rw [abs_mul]; norm_num; linarith
  · rw [LinearIndependent.pair_iff]
    intro c d e
    have e0 := congrArg (fun p : Space => p 0) e
    have e1 := congrArg (fun p : Space => p 1) e
    have e2 := congrArg (fun p : Space => p 2) e
    simp [twistFrame] at e0 e1 e2
    refine ⟨e1, ?_⟩
    rw [← mul_add, mul_eq_zero] at e0 e2
    rcases not_antipodal σ (smoothTransition_mem s) with h | h
    · exact e0.resolve_right h
    · exact e2.resolve_right h

/-- The axis with its framing turned from the angle `θ₀` to the angle `θ₁`. -/
def retwist (θ₀ θ₁ : ℝ → ℝ) (p : ℝ × ℝ) : Space × Space :=
  (axis p.2, twistFrame ((1 - smoothTransition p.1) * θ₀ p.2 + smoothTransition p.1 * θ₁ p.2))

lemma hasDerivAt_axis (σ : ℝ) : HasDerivAt axis (axis 1) σ :=
  hasDerivAt_of_coords fun j => by
    fin_cases j <;> simp [axis, hasDerivAt_id', hasDerivAt_const]

theorem isLocalFamily_retwist {θ₀ θ₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ θ₀) (h₁ : ContDiff ℝ ∞ θ₁)
    (hstd : ∀ σ, 1 / 2 ≤ |σ| → θ₀ σ = θ₁ σ ∧ ∃ k : ℤ, θ₀ σ = k * (2 * π)) :
    IsLocalFamily (retwist θ₀ θ₁) where
  smooth := by
    refine ContDiff.prodMk ?_ ?_
    · exact contDiff_euclidean.2 fun j => by
        fin_cases j <;> simp [axis] <;> fun_prop
    · have := contDiff_mixed (h₀.comp (contDiff_snd (E := ℝ) (F := ℝ)))
        (h₁.comp (contDiff_snd (E := ℝ) (F := ℝ)))
      exact contDiff_euclidean.2 fun j => by
        fin_cases j
        · simpa [twistFrame] using! this.sin
        · simpa [twistFrame] using! contDiff_const
        · simpa [twistFrame] using! this.cos
  standard s σ h := by
    obtain ⟨e, k, hk⟩ := hstd σ h
    refine Prod.ext rfl ?_
    show twistFrame _ = _
    rw [show (1 - smoothTransition s) * θ₀ σ + smoothTransition s * θ₁ σ = θ₀ σ by
      rw [← e]; ring, hk]
    ext i; fin_cases i
    · simpa [twistFrame, vertical] using sin_add_int_mul_two_pi 0 k
    · simp [twistFrame, vertical]
    · simp [twistFrame, vertical, cos_int_mul_two_pi]
  mem_box _ σ h := axis_mem_modelBox.2 (by linarith)
  injective _ _ _ e := axis_injective e
  independent s σ := by
    show LinearIndependent ℝ ![deriv axis σ, twistFrame _]
    rw [(hasDerivAt_axis σ).deriv, LinearIndependent.pair_iff]
    intro c d e
    set θ := (1 - smoothTransition s) * θ₀ σ + smoothTransition s * θ₁ σ
    have e0 := congrArg (fun p : Space => p 0) e
    have e1 := congrArg (fun p : Space => p 1) e
    have e2 := congrArg (fun p : Space => p 2) e
    simp [twistFrame, axis] at e0 e1 e2
    refine ⟨e1, ?_⟩
    by_contra hd
    simp [hd] at e0 e2
    simpa [e0, e2] using sin_sq_add_cos_sq θ

/-- The smoothing into one line, straightened in `w`. -/
def smoothStraighten (p : ℝ × ℝ) : Space × Space :=
  (boxPt (kinkU (32 * p.2)) ((1 - smoothTransition p.1) * smoothedW (32 * p.2) +
      smoothTransition p.1 * (32 * p.2)) 0, vertical)

theorem isLocalFamily_smoothStraighten : IsLocalFamily smoothStraighten := by
  refine isLocalFamily_boxPt (contDiff_scaled contDiff_kinkU _)
    (contDiff_mixed (contDiff_scaled contDiff_smoothedW _) (contDiff_const.mul contDiff_snd))
    contDiff_const contDiff_const (fun s σ h => ?_)
    (fun s σ h => ⟨abs_kinkU_sub_lt _, ?_, by norm_num⟩) (fun s a b hu hw _ => ?_)
    fun s σ => ⟨_, hasDerivAt_boxPt (hasDerivAt_scale contDiff_kinkU 32 σ)
        (hasDerivAt_mix (smoothTransition s)
      (hasDerivAt_scale contDiff_smoothedW 32 σ) ((hasDerivAt_id' σ).const_mul 32))
      (hasDerivAt_const σ 0), linearIndependent_vertical ?_⟩
  · obtain ⟨h1, -⟩ := le_sq_of_half_le h
    refine ⟨kinkU_of_le_sq (by linarith), ?_, rfl, rfl⟩
    rw [smoothedW_of_le_sq (by linarith)]; ring
  · refine abs_mix_lt (smoothTransition_mem s) (abs_smoothedW_lt ?_) ?_ <;>
      (rw [abs_mul]; norm_num; linarith)
  · linarith [smoothed_straighten_injective (smoothTransition_mem s) hu hw]
  · rcases deriv_smoothed_ne_zero (smoothTransition_mem s) (32 * σ) with h | h
    · exact .inl (by simpa using h)
    · refine .inr (ne_of_gt ?_)
      simp
      linarith

/-- The straightened smoothing pushed onto the axis. -/
def smoothFlatten (p : ℝ × ℝ) : Space × Space :=
  (boxPt ((1 - smoothTransition p.1) * kinkU (32 * p.2) + smoothTransition p.1 * 3) (32 * p.2) 0,
      vertical)

lemma isLocalFamily_graph {U : ℝ × ℝ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hstd : ∀ s σ, 1 / 2 ≤ |σ| → U (s, σ) = 3) (hbox : ∀ s σ, |U (s, σ) - 3| < 32) :
    IsLocalFamily fun p : ℝ × ℝ => (boxPt (U p) (32 * p.2) 0, vertical) := by
  refine isLocalFamily_boxPt hU (contDiff_const.mul contDiff_snd) contDiff_const contDiff_const
    (fun s σ h => ⟨hstd s σ h, rfl, rfl, rfl⟩) (fun s σ h => ⟨hbox s σ, ?_, by norm_num⟩)
    (fun s a b _ hw _ => by linarith) fun s σ => ?_
  · rw [abs_mul]; norm_num; linarith
  · exact ⟨_, hasDerivAt_boxPt ((hU.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) σ).hasDerivAt ((hasDerivAt_id' σ).const_mul 32) (hasDerivAt_const σ 0),
      linearIndependent_vertical (.inr (by simp))⟩

theorem isLocalFamily_smoothFlatten : IsLocalFamily smoothFlatten := by
  refine isLocalFamily_graph (contDiff_mixed (contDiff_scaled contDiff_kinkU _) contDiff_const)
    (fun s σ h => ?_) fun s σ => ?_
  · rw [kinkU_of_le_sq (by linarith [(le_sq_of_half_le h).1])]; ring
  · rw [show (1 - smoothTransition s) * kinkU (32 * σ) + smoothTransition s * 3 - 3 =
      (1 - smoothTransition s) * (kinkU (32 * σ) - 3) + smoothTransition s * 0 by ring]
    exact abs_mix_lt (smoothTransition_mem s) (abs_kinkU_sub_lt _) (by norm_num)

/-- The line beside the oval, pushed onto the axis. -/
def ridgeFlatten (p : ℝ × ℝ) : Space × Space :=
  (boxPt ((1 - smoothTransition p.1) * stop (smoothingWidth (32 * p.2)) + smoothTransition p.1 * 3)
      (32 * p.2) 0, vertical)

theorem isLocalFamily_ridgeFlatten : IsLocalFamily ridgeFlatten := by
  refine isLocalFamily_graph (contDiff_mixed
      (contDiff_scaled (contDiff_stop.comp contDiff_smoothingWidth) _)
    contDiff_const) (fun s σ h => ?_) fun s σ => ?_
  · have h16 : 16 ≤ |32 * σ| := by rw [abs_mul]; norm_num; linarith
    rw [stop_of_ge (by linarith [abs_le_smoothingWidth (32 * σ)])]; ring
  · rw [show (1 - smoothTransition s) * stop (smoothingWidth (32 * σ)) + smoothTransition s * 3
          - 3 = (1 - smoothTransition s) * (stop (smoothingWidth (32 * σ)) - 3)
            + smoothTransition s * 0 by ring]
    refine abs_mix_lt (smoothTransition_mem s) ?_ (by norm_num)
    rw [abs_lt]
    constructor <;> linarith [stop_smoothingWidth_pos (32 * σ),
        stop_le_three (smoothingWidth (32 * σ))]

/-- The coordinate `u` of the oval as it is rounded. -/
def roundU (s θ : ℝ) : ℝ := (1 - smoothTransition s) * ovalU θ +
    smoothTransition s * (-8 - 4 * cos θ)

lemma roundU_mem (s θ : ℝ) : roundU s θ ∈ Ico (-13 : ℝ) 0 := by
  refine (convex_Ico (-13 : ℝ) 0) ⟨?_, ovalU_neg θ⟩ ?_ (sub_nonneg.2 (smoothTransition.le_one _))
    (smoothTransition.nonneg _) (sub_add_cancel 1 _)
  · refine ((convex_Ici (-13 : ℝ)) (x := -smoothingWidth (4 * sin θ)) ?_ (y := -10 - 2 * cos θ) ?_
      (sub_nonneg.2 (smoothTransition.le_one _)) (smoothTransition.nonneg _) (sub_add_cancel 1 _))
    · have : |4 * sin θ| ≤ 4 := by rw [abs_mul]; norm_num; exact abs_sin_le_one θ
      exact mem_Ici.2 (by linarith [smoothingWidth_lt (4 * sin θ)])
    · exact mem_Ici.2 (by linarith [cos_le_one θ])
  · constructor <;> linarith [cos_le_one θ, neg_one_le_cos θ]

/-- The oval as a framed closed curve of the cube, rounded as `s` runs from `0` to `1`. -/
def ovalBand (_ : Fin 1) (p : ℝ × ℝ) : TangentBundle (𝓡 3) Space :=
  Closure.lift (boxPt (roundU p.1 (2 * π * p.2)) (4 * sin (2 * π * p.2)) 0)

theorem isSmoothFamily_ovalBand : FramedLink.IsSmoothFamily ovalBand := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => roundU p.1 (2 * π * p.2) :=
    contDiff_mixed (contDiff_scaled contDiff_ovalU _) (by fun_prop)
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      boxPt (roundU p.1 (2 * π * p.2)) (4 * sin (2 * π * p.2)) 0 :=
    contDiff_boxPt hu (by fun_prop) contDiff_const
  have hband : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (ovalBand i) := fun i =>
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
      (contMDiff_iff_contDiff.2 (hc.prodMk contDiff_const) :
        ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space × Space) ∞ fun p : ℝ × ℝ =>
          (boxPt (roundU p.1 (2 * π * p.2)) (4 * sin (2 * π * p.2)) 0, vertical))
  refine ⟨hband, fun s => ⟨fun i => (hband i).comp (contDiff_const.prodMk contDiff_id).contMDiff,
    fun i t => ?_, fun i j a b e => ⟨Subsingleton.elim i j, ?_⟩, fun i t => ?_⟩⟩
  · simp [ovalBand, roundU, ovalU, ovalFar, mul_add, sin_add_two_pi, cos_add_two_pi]
  · obtain ⟨e1, e2, -⟩ := boxPt_eq_iff.1 e
    have hs : sin (2 * π * a) = sin (2 * π * b) := by linarith
    exact Closure.exists_eq_add_int hs (oval_round_injective (smoothTransition_mem s) hs e1)
  · have hv : ∀ {f : ℝ → Space} {d : Space}, HasDerivAt f d t →
        curveVelocity (𝓡 3) f t = d := fun {f d} hd => by
      rw [curveVelocity, mfderiv_eq_fderiv]
      show fderiv ℝ f t 1 = d
      rw [← deriv, hd.deriv]
    have hsc : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hd := hasDerivAt_boxPt
      (hasDerivAt_mix (smoothTransition s) (hasDerivAt_scale contDiff_ovalU (2 * π) t)
        ((hsc.cos.const_mul 4).const_sub (-8)))
      (hsc.sin.const_mul 4) (hasDerivAt_const t 0)
    show LinearIndependent ℝ (M := Space)
      ![curveVelocity (𝓡 3) (fun u => boxPt (roundU s (2 * π * u)) (4 * sin (2 * π * u)) 0) t,
        EuclideanSpace.single 2 1]
    erw [hv hd]
    refine linearIndependent_vertical ?_
    have hπ := pi_pos
    rcases deriv_oval_round_ne_zero (smoothTransition_mem s) (2 * π * t) with h | h
    · exact .inr (by simp [h, hπ.ne'])
    · refine .inl ?_
      simp only [Matrix.cons_val_zero]
      intro e
      refine h (mul_left_cancel₀ (show 2 * π ≠ 0 by positivity) ?_)
      simp at e
      rw [mul_zero]
      linear_combination e

end Canon.Skein.LineKink
