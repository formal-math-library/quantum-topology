import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.Deformation

/-!
# The spine of the twice-punctured disc about a crossing

The spine is the squeezed figure eight of the closed crossing together with a window around the
crossing. Outside the window it is the union of the graphs of a continuous height and of its
negative over the interval between the outermost points, so the two lobes and the outside are
bounded by graphs.
-/

noncomputable section

open Real Set
open scoped ContDiff Topology

namespace Canon.Skein.DiscPlumbing

open Closure TwicePuncturedDisc
open Skein.Torus (squash squash_eq_self)

/-- The window about the crossing: the image of `|u|, |w| ≤ 3/4` in the plane. -/
def window : Set (ℝ × ℝ) := Icc (-(holeScale / 4)) (holeScale / 4) ×ˢ Icc (-(3 / 40)) (3 / 40)

/-- Membership in the window, by absolute values. -/
lemma mem_window {p : ℝ × ℝ} : p ∈ window ↔ |p.1| ≤ holeScale / 4 ∧ |p.2| ≤ 3 / 40 := by
  simp only [window, mem_prod, mem_Icc, abs_le]

/-- The horizontal distance from the centre of the point with parameter `q` of the figure eight. -/
def profileX (q : ℝ) : ℝ := squeezeX √(gsq q)

/-- The vertical distance from the centre of the point with parameter `q` of the figure eight. -/
def profileY (q : ℝ) : ℝ := √(64 * (q * (1 - q))) / 10

/-- The points of the squeezed figure eight, by their parameter. -/
def eightSet : Set (ℝ × ℝ) :=
  {p | ∃ q ∈ Icc (0 : ℝ) 1, |p.1| = profileX q ∧ |p.2| = profileY q}

/-- The spine: the squeezed figure eight and the window about its crossing. -/
def spine : Set (ℝ × ℝ) := range (kinkCurve 0) ∪ window

/-- The horizontal squeeze commutes with taking absolute values. -/
lemma abs_squeezeX (u : ℝ) : |squeezeX u| = squeezeX |u| := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (squeezeX_zero ▸ squeezeX_strictMono.monotone h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (squeezeX_zero ▸ squeezeX_strictMono.monotone h),
      squeezeX_neg]

/-- The squeezed figure eight is the set given by the two profiles. -/
lemma range_kinkCurve : range (kinkCurve 0) = eightSet := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨sn t ^ 2, ⟨sq_nonneg _, sn_sq_le_one t⟩, ?_, ?_⟩
    · simp [kinkCurve, profileX, abs_squeezeX, ← ucoord_sq, sqrt_sq_eq_abs]
    · rw [profileY, ← wcoord_sq, sqrt_sq_eq_abs]
      simp only [kinkCurve, wcoord]
      rw [eq_div_iff (by norm_num : (10 : ℝ) ≠ 0)]
      calc |sn t * cn t * ((1 - 0) * (4 / 5) + 0 * 2)| * 10
          = |sn t * cn t * ((1 - 0) * (4 / 5) + 0 * 2)| * |(10 : ℝ)| := by norm_num
        _ = |8 * sn t * cn t| := by rw [← abs_mul]; congr 1; ring
  · rintro ⟨q, ⟨h0, h1⟩, hx, hy⟩
    obtain ⟨t, ht, ht'⟩ := exists_sn_cn (S := √q) (C := √(1 - q))
      (by rw [sq_sqrt h0, sq_sqrt (by linarith)]; ring)
    have hu : 0 ≤ ucoord t := by
      rw [ucoord, ht]; positivity
    have hX : squeezeX (ucoord t) = |p.1| := by
      rw [hx, profileX, ← sq_sqrt h0, ← ht, ← ucoord_sq, sqrt_sq hu]
    have hY : sn t * cn t * (4 / 5) = |p.2| := by
      rw [hy, profileY, ht, ht', sqrt_mul (by norm_num), sqrt_mul h0,
        show (64 : ℝ) = 8 ^ 2 by norm_num, sqrt_sq (by norm_num)]
      ring
    -- the four sign choices
    have hk : ∀ r, kinkCurve 0 r = (squeezeX (ucoord r), sn r * cn r * (4 / 5)) := fun r => by
      simp [kinkCurve]
    have hneg : ucoord (-t) = -ucoord t ∧ sn (-t) = -sn t ∧ cn (-t) = cn t := by
      simp [ucoord, sn, cn]
    have hhalf : ucoord (t + 1 / 2) = -ucoord t ∧ sn (t + 1 / 2) = -sn t ∧
        cn (t + 1 / 2) = -cn t := by
      have h : 2 * π * (t + 1 / 2) = 2 * π * t + π := by ring
      simp only [ucoord, sn, cn, h, sin_add_pi, cos_add_pi]
      simp
    have hneg_half : ucoord (-t + 1 / 2) = ucoord t ∧ sn (-t + 1 / 2) = sn t ∧
        cn (-t + 1 / 2) = -cn t := by
      have h : 2 * π * (-t + 1 / 2) = π - 2 * π * t := by ring
      simp only [ucoord, sn, cn, h, sin_pi_sub, cos_pi_sub]
      simp
    rcases abs_choice p.1 with e1 | e1 <;> rcases abs_choice p.2 with e2 | e2 <;>
      rw [e1] at hX <;> rw [e2] at hY
    · exact ⟨t, by rw [hk, hX, hY]⟩
    · refine ⟨-t + 1 / 2, ?_⟩
      rw [hk, hneg_half.1, hneg_half.2.1, hneg_half.2.2, hX]
      ext <;> simp [hY]
    · refine ⟨t + 1 / 2, ?_⟩
      rw [hk, hhalf.1, hhalf.2.1, hhalf.2.2, squeezeX_neg, hX]
      ext <;> simp [hY]
    · refine ⟨-t, ?_⟩
      rw [hk, hneg.1, hneg.2.1, hneg.2.2, squeezeX_neg, hX]
      ext <;> simp [hY]

/-- The horizontal profile is continuous. -/
lemma continuous_profileX : Continuous profileX :=
  contDiff_squeezeX.continuous.comp (continuous_sqrt.comp
    (continuous_id.mul ((continuous_const.mul (continuous_const.sub continuous_id)).add
      contDiff_push.continuous)))

/-- The horizontal profile increases on the unit interval. -/
lemma strictMonoOn_profileX : StrictMonoOn profileX (Icc 0 1) := fun a ha b hb hab =>
  squeezeX_strictMono <| Real.sqrt_lt_sqrt
    ((mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) (mul_nonneg ha.1 (sub_nonneg.2 ha.2))).trans
      (le_gsq ha.1))
    (strictMonoOn_gsq ha hb hab)

/-- The horizontal profile starts at the centre. -/
lemma profileX_zero : profileX 0 = 0 := by simp [profileX, gsq, squeezeX_zero]

/-- The half-width of the spine. -/
def spineWidth : ℝ := profileX 1

/-- The spine reaches beyond both punctures. -/
lemma two_lt_spineWidth : 2 < spineWidth := by
  rw [← squeezeX_nine, spineWidth, profileX]
  refine squeezeX_strictMono ((Real.lt_sqrt (by norm_num)).2 ?_)
  have := le_push (show (1 : ℝ) / 2 ≤ 1 by norm_num)
  simp only [gsq, sub_self, mul_zero, zero_add, one_mul]
  linarith

/-- The window is narrower than the distance of the punctures from the centre. -/
lemma holeScale_div_four_lt : holeScale / 4 < 1 := by
  nlinarith [holeScale_sq, holeScale_pos]

/-- The parameter of the figure eight at a horizontal distance from the centre. -/
theorem exists_parameter : ∃ Q : ℝ → ℝ, Continuous Q ∧ (∀ x, Q x ∈ Icc (0 : ℝ) 1) ∧
    (∀ q ∈ Icc (0 : ℝ) 1, Q (profileX q) = q) ∧
    (∀ x ∈ Icc 0 spineWidth, profileX (Q x) = x) ∧ ∀ x, spineWidth ≤ x → Q x = 1 := by
  have h0w : 0 ≤ spineWidth := two_lt_spineWidth.le.trans' (by norm_num)
  have hmono := strictMonoOn_profileX
  have hmaps : ∀ q : Icc (0 : ℝ) 1, profileX q ∈ Icc (0 : ℝ) spineWidth := fun q =>
    ⟨profileX_zero.ge.trans (hmono.monotoneOn (left_mem_Icc.2 zero_le_one) q.2 q.2.1),
      hmono.monotoneOn q.2 (right_mem_Icc.2 zero_le_one) q.2.2⟩
  let f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) spineWidth := fun q => ⟨profileX q, hmaps q⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (hmono.injOn a.2 b.2 (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨q, hq, hqy⟩ := intermediate_value_Icc zero_le_one continuous_profileX.continuousOn
      (show (y : ℝ) ∈ Icc (profileX 0) (profileX 1) by rw [profileX_zero]; exact y.2)
    exact ⟨⟨q, hq⟩, Subtype.ext hqy⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((continuous_profileX.comp continuous_subtype_val).subtype_mk hmaps)
  have hef : ∀ q, e q = f q := fun q => rfl
  refine ⟨fun x => IccExtend h0w (fun y => (e.symm y : ℝ)) x,
    (continuous_subtype_val.comp e.symm.continuous).Icc_extend', fun x => (e.symm _).2,
    fun q hq => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · show IccExtend h0w _ (profileX q) = q
    rw [IccExtend_of_mem h0w _ (hmaps ⟨q, hq⟩)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨q, hq⟩)
  · show profileX (IccExtend h0w _ x) = x
    rw [IccExtend_of_mem h0w _ hx]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  · show IccExtend h0w _ x = 1
    rw [IccExtend_of_right_le h0w _ hx]
    exact congrArg Subtype.val ((e.symm_apply_eq).2
      (Subtype.ext (show spineWidth = profileX (1 : ℝ) from rfl) :
        (⟨spineWidth, right_mem_Icc.2 h0w⟩ : Icc (0 : ℝ) spineWidth) =
          e ⟨1, right_mem_Icc.2 zero_le_one⟩))

/-- At the edge of the window the figure eight leaves through a corner. -/
lemma profileY_of_profileX_le {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (h : profileX q ≤ holeScale / 4) :
    profileY q ≤ 3 / 40 ∧ (profileX q = holeScale / 4 → profileY q = 3 / 40) := by
  have hwin : squeezeX (3 / 4) = holeScale / 4 := by
    rw [squeezeX, squash_eq_self (by norm_num)]; ring
  have hu : √(gsq q) ≤ 3 / 4 := squeezeX_strictMono.le_iff_le.1 (h.trans hwin.ge)
  have hg : gsq q ≤ (3 / 4) ^ 2 := (Real.sqrt_le_left (by norm_num)).1 hu
  have hq' := le_quarter_of_gsq_lt hq.1 hq.2 (by linarith)
  rw [profileY, ← gsq_of_le (by linarith)]
  refine ⟨by linarith, fun he => ?_⟩
  rw [squeezeX_strictMono.injective (he.trans hwin.symm)]
  norm_num

/-- Outside the window the spine is the graph, up to sign, of a continuous even height, which
vanishes beyond the half-width and is positive before it. -/
theorem exists_height : ∃ H : ℝ → ℝ, Continuous H ∧ (∀ x, H (-x) = H x) ∧
    (∀ x, 0 ≤ H x ∧ H x ≤ 1 / 2) ∧ (∀ x, |x| ≤ holeScale / 4 → H x = 3 / 40) ∧
    (∀ x, spineWidth ≤ |x| → H x = 0) ∧ (∀ x, |x| < spineWidth → 0 < H x) ∧
    ∀ p : ℝ × ℝ, p ∈ spine ↔ (|p.1| ≤ holeScale / 4 ∧ |p.2| ≤ 3 / 40) ∨
      (holeScale / 4 ≤ |p.1| ∧ |p.1| ≤ spineWidth ∧ |p.2| = H p.1) := by
  obtain ⟨Q, hQc, hQI, hQX, hXQ, hQ1⟩ := exists_parameter
  have ha : 0 < holeScale / 4 := by linarith [holeScale_pos]
  have haw : holeScale / 4 < spineWidth := by linarith [holeScale_div_four_lt, two_lt_spineWidth]
  let H : ℝ → ℝ := fun x => if |x| ≤ holeScale / 4 then 3 / 40 else profileY (Q |x|)
  have hYc : Continuous profileY :=
    (continuous_sqrt.comp (continuous_const.mul (continuous_id.mul
      (continuous_const.sub continuous_id)))).div_const _
  have hbd : ∀ x, |x| = holeScale / 4 → (3 / 40 : ℝ) = profileY (Q |x|) := fun x hx => by
    have hx' := hXQ |x| ⟨abs_nonneg x, hx.le.trans haw.le⟩
    exact ((profileY_of_profileX_le (hQI _) (hx'.le.trans hx.le)).2 (hx'.trans hx)).symm
  have hY : ∀ q ∈ Icc (0 : ℝ) 1, 0 ≤ profileY q ∧ profileY q ≤ 1 / 2 := fun q hq => by
    refine ⟨by unfold profileY; positivity, ?_⟩
    rw [profileY, div_le_iff₀ (by norm_num)]
    refine (Real.sqrt_le_left (by norm_num)).2 ?_
    nlinarith [sq_nonneg (q - 1 / 2)]
  refine ⟨H, continuous_if_le continuous_abs continuous_const continuousOn_const
      (hYc.comp (hQc.comp continuous_abs)).continuousOn hbd, fun x => by simp [H],
    fun x => ?_, fun x hx => if_pos hx, fun x hx => ?_, fun x hx => ?_, fun p => ?_⟩
  · simp only [H]
    split_ifs with h
    · norm_num
    · exact hY _ (hQI _)
  · simp only [H]
    rw [if_neg (by linarith), hQ1 _ hx, profileY]
    norm_num
  · simp only [H]
    split_ifs with h
    · norm_num
    · have hx' := hXQ |x| ⟨abs_nonneg x, hx.le⟩
      have h0 : Q |x| ≠ 0 := fun e => by rw [e, profileX_zero] at hx'; linarith
      have h1 : Q |x| ≠ 1 := fun e => by
        rw [e] at hx'
        have : spineWidth = |x| := hx'
        linarith
      have := (hQI |x|).1.lt_of_ne' h0
      have := sub_pos.2 ((hQI |x|).2.lt_of_ne h1)
      unfold profileY
      positivity
  · rw [spine, range_kinkCurve, mem_union, mem_window]
    constructor
    · rintro (⟨q, hq, hx, hy⟩ | h)
      · rcases le_or_gt |p.1| (holeScale / 4) with h | h
        · exact .inl ⟨h, hy ▸ (profileY_of_profileX_le hq (hx ▸ h)).1⟩
        · refine .inr ⟨h.le, hx ▸ strictMonoOn_profileX.monotoneOn hq
            (right_mem_Icc.2 zero_le_one) hq.2, ?_⟩
          simp only [H, if_neg (not_le.2 h), hy, hx, hQX q hq]
      · exact .inl h
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact .inr h
      · refine .inl ⟨Q |p.1|, hQI _, (hXQ _ ⟨abs_nonneg _, h2⟩).symm, h3.trans ?_⟩
        simp only [H]
        split_ifs with h
        · exact hbd _ (le_antisymm h h1)
        · rfl

end Canon.Skein.DiscPlumbing

end
