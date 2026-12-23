import Canon.Other.Proofs.Lemmas.Topology.Plane.SlitPush

/-!
# Opening a star into a puncture

Finitely many segments from the origin with distinct directions are opened into the origin by a
diffeomorphism of the punctured plane onto the plane less the star, the identity off the unit
disc. Near the origin it reads in one function, constant on rays, on which side of given curves
through the tips its values lie. It moves only points near each segment, and those along it.

## Main definitions

* `Canon.StarPush.star`, `Canon.StarPush.starFunction`, `Canon.StarPush.IsStarPush`

## Main results

* `Canon.StarPush.exists_isStarPush`
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped ContDiff

namespace Canon.StarPush

open SlitPush

/-- The origin and the segments from it to the points. -/
def star (points : Finset ℂ) : Set ℂ :=
  insert 0 (⋃ p ∈ points, segment ℝ 0 p)

/-- Positive on the narrow sectors about the directions of the points, zero on their rays. -/
def starFunction (m : ℝ) (points : Finset ℂ) (w : ℂ) : ℝ :=
  -∏ p ∈ points, -rayFunction m (w / p)

/-- The wide sector about the positive real axis. -/
def cone (c : ℝ) : Set ℂ := {ζ | 0 < ζ.re ∧ |ζ.im| < c * ζ.re}

variable {points : Finset ℂ} {m : ℝ} {p w : ℂ}

/-- A point is on the segment to `p` when its quotient by `p` is in the unit interval. -/
theorem mem_segment_zero_iff (hp : p ≠ 0) {y : ℂ} :
    y ∈ segment ℝ 0 p ↔ y / p ∈ Complex.ofReal '' Icc 0 1 := by
  rw [segment_eq_image]
  simp only [smul_zero, zero_add, mem_image, Complex.real_smul]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  rw [eq_div_iff hp]

/-- A point other than the origin lies on a ray of the star function exactly if it does so for one
of the points, provided the sectors are disjoint. -/
theorem starFunction_sign
    (hsep : ∀ p ∈ points, ∀ q ∈ points, q ≠ p → 0 ≤ rayFunction m (w / p) →
      rayFunction m (w / q) < 0)
    (hp : p ∈ points) (h : 0 ≤ rayFunction m (w / p)) :
    ∃ P > 0, starFunction m points w = P * rayFunction m (w / p) := by
  classical
  refine ⟨∏ q ∈ points.erase p, -rayFunction m (w / q), Finset.prod_pos fun q hq =>
    neg_pos.2 (hsep p hp q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq) h), ?_⟩
  rw [starFunction, ← Finset.mul_prod_erase _ _ hp]
  ring

/-- Off all sectors the star function is negative. -/
theorem starFunction_neg (h : ∀ p ∈ points, rayFunction m (w / p) < 0) :
    starFunction m points w < 0 :=
  neg_neg_iff_pos.2 (Finset.prod_pos fun p hp => neg_pos.2 (h p hp))

/-- The star function is smooth off the origin. -/
theorem contDiffAt_starFunction (m : ℝ) (h0 : ∀ p ∈ points, p ≠ 0) (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (starFunction m points) w :=
  (contDiffAt_prod fun p hp => ((contDiffAt_rayFunction m (div_ne_zero hw (h0 p hp))).comp w
    (contDiffAt_id.mul contDiffAt_const)).neg).neg

/-- `Φ` opens the star: it carries the punctured plane diffeomorphically onto the complement of
the star, is the identity off the unit disc, keeps the coordinate across each segment in its
sector and near the origin reads the side of the curves `H = 0` at the points in the star
function, outer side to positive. What it moves stays in the set `O p` about the segment to `p`,
where it stretches the direction of `p` along itself. -/
structure IsStarPush (points : Finset ℂ) (m ρ : ℝ) (H : ℂ → ℝ) (V Neg : Set ℂ) (O : ℂ → Set ℂ)
    (Φ : ℂ → ℂ) : Prop where
  contDiffAt : ∀ w ≠ 0, ContDiffAt ℝ ∞ Φ w
  bijective_fderiv : ∀ w ≠ 0, Bijective (fderiv ℝ Φ w)
  bijOn : BijOn Φ {0}ᶜ (star points)ᶜ
  eq_self : ∀ w, 1 ≤ ‖w‖ → Φ w = w
  separated : ∀ w ≠ 0, ∀ p ∈ points, ∀ q ∈ points, q ≠ p → 0 ≤ rayFunction m (w / p) →
    rayFunction m (w / q) < 0
  im_eq : ∀ w ≠ 0, ∀ p ∈ points, 0 ≤ rayFunction m (w / p) → (Φ w / p).im = (w / p).im
  axis : ∀ w ≠ 0, Φ =ᶠ[𝓝 w] id ∨
    ∃ p ∈ points, w ∈ O p ∧ Φ w ∈ O p ∧ ∃ t : ℝ, 0 < t ∧ fderiv ℝ Φ w p = t • p
  segment_push : ∀ p ∈ points, ∀ s ∈ Ioc (0 : ℝ) 1,
    ∃ t : ℝ, 1 < t ∧ Φ (s • p) = t • p ∧ segment ℝ p (t • p) ⊆ O p
  tendsto_tip : ∀ p ∈ points,
    Tendsto Φ (𝓝[{w | w ≠ 0 ∧ rayFunction m (w / p) = 0}] 0) (𝓝 p)
  pos : ∀ w ≠ 0, ‖w‖ < ρ → 0 < starFunction m points w → Φ w ∈ V ∧ 0 < H (Φ w)
  zero : ∀ w ≠ 0, ‖w‖ < ρ → starFunction m points w = 0 → Φ w ∈ V ∧ H (Φ w) = 0 ∧
    ∃ v, 0 < fderiv ℝ (starFunction m points) w v ∧ 0 < fderiv ℝ H (Φ w) (fderiv ℝ Φ w v)
  neg : ∀ w ≠ 0, ‖w‖ < ρ → starFunction m points w < 0 → Φ w ∈ Neg ∨ (Φ w ∈ V ∧ H (Φ w) < 0)

/-- Points in narrow sectors about two directions have almost equal directions. -/
theorem eq_of_mem_cone {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : 0 < (q / p).re → 2 * c / (1 - c ^ 2) * (q / p).re < |(q / p).im|)
    (hwp : w / p ∈ cone c) (hwq : w / q ∈ cone c) : False := by
  obtain ⟨hx, hxy⟩ := hwp
  obtain ⟨hu, huv⟩ := hwq
  have hξ : w / q ≠ 0 := fun h => by simp [h] at hu
  have hw : w ≠ 0 := fun h => by simp [h] at hu
  have hns : 0 < Complex.normSq (w / q) := Complex.normSq_pos.2 hξ
  have e : q / p = w / p / (w / q) := by field_simp
  generalize w / p = ζ at hx hxy e
  generalize w / q = ξ at hu huv hns e
  have hre : (q / p).re * Complex.normSq ξ = ζ.re * ξ.re + ζ.im * ξ.im := by
    rw [e, Complex.div_re]; field_simp
  have him : (q / p).im * Complex.normSq ξ = ζ.im * ξ.re - ζ.re * ξ.im := by
    rw [e, Complex.div_im]; field_simp
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith
  have hxu : 0 < ζ.re * ξ.re := mul_pos hx hu
  have h1 : |ζ.im * ξ.im| ≤ c ^ 2 * (ζ.re * ξ.re) := by
    rw [abs_mul]
    calc |ζ.im| * |ξ.im| ≤ c * ζ.re * (c * ξ.re) :=
          mul_le_mul hxy.le huv.le (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h2 : |ζ.im * ξ.re - ζ.re * ξ.im| ≤ 2 * c * (ζ.re * ξ.re) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_pos hu]
    nlinarith
  have h3 : (1 - c ^ 2) * (ζ.re * ξ.re) ≤ (q / p).re * Complex.normSq ξ := by
    rw [hre]; nlinarith [(abs_le.1 h1).1]
  have hR : 0 < (q / p).re := by
    by_contra h
    nlinarith
  have h4 := hpq hR
  rw [div_mul_eq_mul_div, div_lt_iff₀ hc2] at h4
  have h5 : |(q / p).im| * Complex.normSq ξ ≤ 2 * c * (ζ.re * ξ.re) := by
    rw [← abs_of_pos hns, ← abs_mul, him]; exact h2
  nlinarith [mul_lt_mul_of_pos_right h4 hns, mul_le_mul_of_nonneg_left h5 hc2.le,
    mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 2 * c)]

/-- Distinct directions have disjoint narrow sectors. -/
theorem exists_separated (h0 : ∀ p ∈ points, p ≠ 0)
    (hdir : ∀ p ∈ points, ∀ q ∈ points, ∀ t : ℝ, 0 < t → q = (t : ℂ) * p → q = p) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ w : ℂ, ∀ p ∈ points, ∀ q ∈ points, w / p ∈ cone c → w / q ∈ cone c → p = q := by
  classical
  have key : ∀ p ∈ points, ∀ q ∈ points, ∀ᶠ c in 𝓝[>] (0 : ℝ),
      q ≠ p → 0 < (q / p).re → 2 * c / (1 - c ^ 2) * (q / p).re < |(q / p).im| := by
    intro p hp q hq
    by_cases hbad : q ≠ p ∧ 0 < (q / p).re
    swap
    · exact Eventually.of_forall fun c h1 h2 => absurd ⟨h1, h2⟩ hbad
    have him : 0 < |(q / p).im| := abs_pos.2 fun h => hbad.1 <| hdir p hp q hq _ hbad.2 <| by
      rw [show ((q / p).re : ℂ) = q / p from Complex.ext rfl (by simp [h]),
        div_mul_cancel₀ _ (h0 p hp)]
    have ht : Tendsto (fun c : ℝ => 2 * c / (1 - c ^ 2) * (q / p).re) (𝓝[>] 0) (𝓝 0) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have : ContinuousAt (fun c : ℝ => 2 * c / (1 - c ^ 2) * (q / p).re) 0 :=
        ((continuousAt_const.mul continuousAt_id).div
          (continuousAt_const.sub (continuousAt_id.pow 2)) (by norm_num)).mul continuousAt_const
      simpa using this.tendsto
    filter_upwards [ht.eventually (gt_mem_nhds him)] with c hc _ _ using hc
  obtain ⟨c, ⟨hall, hc0⟩, hc1⟩ := ((((eventually_all_finset points).2 fun p hp =>
    (eventually_all_finset points).2 fun q hq => key p hp q hq).and self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one' ℝ)))).exists
  exact ⟨c, hc0, hc1, fun w p hp q hq hwp hwq => by_contra fun hne =>
    eq_of_mem_cone hc0 hc1 (h0 p hp) (h0 q hq) (hall p hp q hq (Ne.symm hne)) hwp hwq⟩

/-- A sector is in the cone of its slope and of any larger. -/
theorem sector_subset_cone {c c' U : ℝ} (h : c ≤ c') : sector c U ⊆ cone c' :=
  fun _ hz => ⟨hz.1, hz.2.2.trans_le (mul_le_mul_of_nonneg_right h hz.1.le)⟩

/-- Where the ray function is not negative the point is in the wide sector. -/
theorem mem_cone_of_rayFunction_nonneg {c : ℝ} {ζ : ℂ} (hm : 0 < m) (hmc : m < c)
    (h : 0 ≤ rayFunction m ζ) : ζ ∈ cone c := by
  have hre : 0 < ζ.re := by
    by_contra h'
    exact (rayFunction_neg_of_re_nonpos m (not_lt.1 h')).not_ge h
  obtain ⟨h1, h2⟩ := rayFunction_sign hm hre
  refine ⟨hre, ?_⟩
  have hlt : m * ζ.re < c * ζ.re := mul_lt_mul_of_pos_right hmc hre
  rcases h.eq_or_lt with e | e
  · rwa [h2.1 e.symm]
  · exact (h1.1 e).trans hlt

/-- Thin boxes about a segment from the origin lie in a neighbourhood of it. -/
theorem eventually_thin_box {A : Set ℂ} (hA : IsOpen A) (h : segment ℝ 0 p ⊆ A) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ζ : ℂ, ζ.re ∈ Icc 0 (1 + η) → |ζ.im| ≤ η * ζ.re → p * ζ ∈ A := by
  have hcomp : IsCompact (segment ℝ (0 : ℂ) p) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨ε, hε, hsub⟩ := hcomp.exists_thickening_subset_open hA h
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ 1 ∧ 3 * η * ‖p‖ < ε := nhdsWithin_le_nhds
    ((eventually_le_nhds zero_lt_one).and (Continuous.continuousAt (by fun_prop)
      |>.eventually_lt_const (by simpa using hε)))
  filter_upwards [hev, self_mem_nhdsWithin] with η ⟨hη1, hηε⟩ (hη : 0 < η) ζ hre him
  refine hsub (Metric.mem_thickening_iff.2 ⟨(min ζ.re 1) • p, ?_, ?_⟩)
  · rw [segment_eq_image]
    exact ⟨min ζ.re 1, ⟨le_min hre.1 zero_le_one, min_le_right _ _⟩, by simp⟩
  · rw [dist_eq_norm, Complex.real_smul, mul_comm p, ← sub_mul, norm_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hηε
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    have : |ζ.re - min ζ.re 1| ≤ η := by
      rcases le_total ζ.re 1 with h | h
      · simp [min_eq_left h, hη.le]
      · rw [min_eq_right h, abs_le]; constructor <;> linarith [hre.2]
    nlinarith [hre.2]

open Classical in
/-- The pushes of the single slits, glued. -/
def glue (points : Finset ℂ) (c : ℝ) (F : ℂ → ℂ → ℂ) (w : ℂ) : ℂ :=
  if h : ∃ p ∈ points, w / p ∈ cone c then h.choose * F h.choose (w / h.choose) else w

/-- **Opening a star.** -/
theorem exists_isStarPush (hp : ∀ p ∈ points, p ≠ 0 ∧ ‖p‖ < 1)
    (hdir : ∀ p ∈ points, ∀ q ∈ points, ∀ t : ℝ, 0 < t → q = (t : ℂ) * p → q = p)
    {H : ℂ → ℝ} {V Neg : Set ℂ} (hV : IsOpen V) (hpV : (points : Set ℂ) ⊆ V)
    (hH : ContDiffOn ℝ ∞ H V) (hH0 : ∀ p ∈ points, H p = 0)
    (hd : ∀ p ∈ points, 0 < fderiv ℝ H p p) (hNeg : IsOpen Neg) (h0Neg : (0 : ℂ) ∈ Neg)
    (hseg : ∀ p ∈ points, ∀ s ∈ Ico (0 : ℝ) 1, (s : ℂ) * p ∈ Neg) {O : ℂ → Set ℂ}
    (hO : ∀ p ∈ points, IsOpen (O p)) (hpO : ∀ p ∈ points, segment ℝ 0 p ⊆ O p) :
    ∃ m > 0, ∃ ρ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ Φ, IsStarPush points m ρ H V Neg O Φ := by
  classical
  have h0 : ∀ p ∈ points, p ≠ 0 := fun p h => (hp p h).1
  obtain ⟨C, hC, hC1, hsep⟩ := exists_separated h0 hdir
  -- the size of the sectors
  obtain ⟨η, ⟨⟨hηsmall, hηO⟩, hηC⟩, hη⟩ : ∃ η : ℝ, (((∀ p ∈ points,
      ‖p‖ * ((1 + η) * (1 + η)) < 1) ∧ ∀ p ∈ points, ∀ ζ : ℂ, ζ.re ∈ Icc 0 (1 + η) →
        |ζ.im| ≤ η * ζ.re → p * ζ ∈ O p) ∧ η < C / 2) ∧ 0 < η := by
    refine (((((eventually_all_finset points).2 fun p hp' => ?_).and
      ((eventually_all_finset points).2 fun p hp' => eventually_thin_box (hO p hp')
        (hpO p hp'))).and
      (nhdsWithin_le_nhds (gt_mem_nhds (by linarith : (0 : ℝ) < C / 2)))).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    have hc : Continuous fun η : ℝ => ‖p‖ * ((1 + η) * (1 + η)) := by fun_prop
    exact nhdsWithin_le_nhds (hc.continuousAt.eventually_lt_const (by simpa using (hp p hp').2))
  set c := η
  set U := 1 + η
  set m := η / 2 with hm_def
  have hm : 0 < m := by positivity
  have hmc : m < c := by simp only [c, m]; linarith
  have hF : ∀ p ∈ points, ∃ ρ > 0, ∃ F,
      IsSlitPush c U m ρ (fun ζ => H (p * ζ)) ((fun ζ => p * ζ) ⁻¹' V)
        ((fun ζ => p * ζ) ⁻¹' Neg) F := by
    intro p hp'
    have hmul : ContDiff ℝ ∞ fun ζ : ℂ => p * ζ := contDiff_const.mul contDiff_id
    refine exists_isSlitPush hm hmc (by linarith)
      ((hV.preimage hmul.continuous).mem_nhds (by simpa using hpV hp'))
      (hH.comp hmul.contDiffOn (mapsTo_preimage _ _)) (by simpa using hH0 p hp') ?_
      (hNeg.preimage hmul.continuous) ?_
    · have h1 : HasFDerivAt (fun ζ : ℂ => p * ζ) (p • ContinuousLinearMap.id ℝ ℂ) 1 :=
        (hasFDerivAt_id (1 : ℂ)).const_mul p
      have h2 : HasFDerivAt H (fderiv ℝ H p) (p * 1) := by
        rw [mul_one]
        exact ((hH.contDiffAt (hV.mem_nhds (hpV hp'))).differentiableAt (by simp)).hasFDerivAt
      have h3 : HasFDerivAt (fun ζ : ℂ => H (p * ζ))
          ((fderiv ℝ H p).comp (p • ContinuousLinearMap.id ℝ ℂ)) 1 := h2.comp (1 : ℂ) h1
      rw [h3.fderiv]
      simpa using hd p hp'
    · rintro _ ⟨s, hs, rfl⟩
      simpa [mul_comm] using hseg p hp' s hs
  choose! r hr F hF using hF
  set Φ := glue points C F
  have hcone : ∀ p ∈ points, ∀ w, w / p ∈ cone C → Φ w = p * F p (w / p) := by
    intro p hp' w hw
    have h : ∃ q ∈ points, w / q ∈ cone C := ⟨p, hp', hw⟩
    simp only [Φ, glue, dif_pos h]
    rw [hsep w _ h.choose_spec.1 p hp' h.choose_spec.2 hw]
  have hout : ∀ w, (∀ p ∈ points, w / p ∉ sector c U) → Φ w = w := by
    intro w hw
    by_cases h : ∃ p ∈ points, w / p ∈ cone C
    · obtain ⟨p, hp', hwp⟩ := h
      rw [hcone p hp' w hwp, (hF p hp').eq_self _ (hw p hp'), mul_div_cancel₀ _ (h0 p hp')]
    · simp only [Φ, glue, dif_neg h]
  have hloc : ∀ w ≠ 0, (∃ p ∈ points, w / p ∈ cone C ∧
      Φ =ᶠ[𝓝 w] fun z => p * F p (z / p)) ∨ Φ =ᶠ[𝓝 w] id := by
    intro w hw
    by_cases h : ∃ p ∈ points, w / p ∈ cone C
    · obtain ⟨p, hp', hwp⟩ := h
      refine .inl ⟨p, hp', hwp, ?_⟩
      have hopen : IsOpen {z : ℂ | z / p ∈ cone C} :=
        ((isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im)
            (continuous_const.mul Complex.continuous_re))).preimage (continuous_id.div_const p)
      filter_upwards [hopen.mem_nhds hwp] with z hz using hcone p hp' z hz
    · push Not at h
      refine .inr ?_
      have : ∀ p ∈ points, ∀ᶠ z in 𝓝 w, z / p ∉ sector c U := by
        intro p hp'
        have hne : w / p ≠ 0 := div_ne_zero hw (h0 p hp')
        have hd' : (w / p).re < 0 ∨ c * (w / p).re < |(w / p).im| := by
          rcases lt_trichotomy (w / p).re 0 with h' | h' | h'
          · exact .inl h'
          · refine .inr ?_
            rw [h', mul_zero]
            exact abs_pos.2 fun e => hne (Complex.ext h' e)
          · have hlt : C * (w / p).re ≤ |(w / p).im| := not_lt.1 fun e => h p hp' ⟨h', e⟩
            exact .inr (lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) h') hlt)
        have hopen : IsOpen {z : ℂ | (z / p).re < 0 ∨ c * (z / p).re < |(z / p).im|} :=
          ((isOpen_lt Complex.continuous_re continuous_const).union
            (isOpen_lt (continuous_const.mul Complex.continuous_re)
              (continuous_abs.comp Complex.continuous_im))).preimage (continuous_id.div_const p)
        filter_upwards [hopen.mem_nhds hd'] with z hz hmem
        rcases hz with hz | hz
        · exact hz.not_gt hmem.1
        · exact hz.not_gt hmem.2.2
      filter_upwards [(eventually_all_finset points).2 this] with z hz using hout z hz
  -- a point moves inside its sector
  have hsec : ∀ p ∈ points, ∀ ζ ≠ 0, ζ ∈ sector c U → F p ζ ∈ sector c U := by
    intro p hp' ζ hζ hs
    by_contra h
    have h1 := (hF p hp').eq_self _ h
    have hne : F p ζ ≠ 0 := fun e =>
      (hF p hp').bijOn.mapsTo (show ζ ∈ ({0}ᶜ : Set ℂ) from hζ)
        ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [e]⟩
    exact h (((hF p hp').bijOn.injOn hne hζ h1).symm ▸ hs)
  have hcC : ∀ {z : ℂ}, z ∈ sector c U → z ∈ cone C := fun hz =>
    sector_subset_cone (by linarith) hz
  have hmem : ∀ w : ℂ, (∃ p ∈ points, w / p ∈ sector c U ∧ Φ w = p * F p (w / p)) ∨
      ((∀ p ∈ points, w / p ∉ sector c U) ∧ Φ w = w) := fun w => by
    by_cases h : ∃ p ∈ points, w / p ∈ sector c U
    · obtain ⟨p, hp', hs⟩ := h
      exact .inl ⟨p, hp', hs, hcone p hp' w (hcC hs)⟩
    · push Not at h
      exact .inr ⟨h, hout w h⟩
  have hsegcone : ∀ p ∈ points, ∀ z : ℂ, z ≠ 0 → z ∈ segment ℝ 0 p → z / p ∈ sector c U := by
    intro p hp' z hz hzs
    obtain ⟨t, ht, e⟩ := (mem_segment_zero_iff (h0 p hp')).1 hzs
    have ht0 : 0 < t := ht.1.lt_of_ne fun h => div_ne_zero hz (h0 p hp') (by rw [← e, ← h]; simp)
    rw [← e]
    exact ⟨by simpa using ht0, by simp only [Complex.ofReal_re, U]; linarith [ht.2],
      by simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero]; positivity⟩
  have hbij : BijOn Φ {0}ᶜ (star points)ᶜ := by
    refine ⟨fun w hw hbad => ?_, fun w hw z hz e => ?_, fun y hy => ?_⟩
    · have hw : w ≠ 0 := hw
      rcases hmem w with ⟨p, hp', hs, e⟩ | ⟨hno, e⟩
      · rw [e] at hbad
        have hnot := (hF p hp').bijOn.mapsTo
          (show w / p ∈ ({0}ᶜ : Set ℂ) from div_ne_zero hw (h0 p hp'))
        have hne : F p (w / p) ≠ 0 := fun h => hnot ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h]⟩
        have hne' : p * F p (w / p) ≠ 0 := mul_ne_zero (h0 p hp') hne
        simp only [star, mem_insert_iff, hne', false_or, mem_iUnion] at hbad
        obtain ⟨q, hq, hzs⟩ := hbad
        have h1 : p * F p (w / p) / p ∈ cone C := by
          rw [mul_div_cancel_left₀ _ (h0 p hp')]
          exact hcC (hsec p hp' _ (div_ne_zero hw (h0 p hp')) hs)
        obtain rfl := hsep _ p hp' q hq h1 (hcC (hsegcone q hq _ hne' hzs))
        rw [mem_segment_zero_iff (h0 p hp'), mul_div_cancel_left₀ _ (h0 p hp')] at hzs
        exact hnot hzs
      · rw [e] at hbad
        simp only [star, mem_insert_iff, hw, false_or, mem_iUnion] at hbad
        obtain ⟨q, hq, hzs⟩ := hbad
        exact hno q hq (hsegcone q hq w hw hzs)
    · have hw : w ≠ 0 := hw
      have hz : z ≠ 0 := hz
      rcases hmem w with ⟨p, hp', hs, ew⟩ | ⟨hno, ew⟩ <;>
        rcases hmem z with ⟨q, hq, hs', ez⟩ | ⟨hno', ez⟩ <;> rw [ew, ez] at e
      · have h1 : p * F p (w / p) / p ∈ cone C := by
          rw [mul_div_cancel_left₀ _ (h0 p hp')]
          exact hcC (hsec p hp' _ (div_ne_zero hw (h0 p hp')) hs)
        have h2 : p * F p (w / p) / q ∈ cone C := by
          rw [e, mul_div_cancel_left₀ _ (h0 q hq)]
          exact hcC (hsec q hq _ (div_ne_zero hz (h0 q hq)) hs')
        obtain rfl := hsep _ p hp' q hq h1 h2
        exact (div_left_inj' (h0 p hp')).1 ((hF p hp').bijOn.injOn (div_ne_zero hw (h0 p hp'))
          (div_ne_zero hz (h0 p hp')) (mul_left_cancel₀ (h0 p hp') e))
      · refine absurd ?_ (hno' p hp')
        rw [← e, mul_div_cancel_left₀ _ (h0 p hp')]
        exact hsec p hp' _ (div_ne_zero hw (h0 p hp')) hs
      · refine absurd ?_ (hno q hq)
        rw [e, mul_div_cancel_left₀ _ (h0 q hq)]
        exact hsec q hq _ (div_ne_zero hz (h0 q hq)) hs'
      · exact e
    · have hy0 : y ≠ 0 := fun h => hy (h ▸ mem_insert _ _)
      by_cases h : ∃ p ∈ points, y / p ∈ sector c U
      · obtain ⟨p, hp', hs⟩ := h
        obtain ⟨z, hz, e⟩ := (hF p hp').bijOn.surjOn
          (show y / p ∈ (Complex.ofReal '' Icc 0 1)ᶜ from fun hm' => hy <| mem_insert_of_mem _ <|
            mem_iUnion₂.2 ⟨p, hp', (mem_segment_zero_iff (h0 p hp')).2 hm'⟩)
        have hzs : z ∈ sector c U := by
          by_contra h'
          rw [(hF p hp').eq_self z h'] at e
          exact h' (e ▸ hs)
        refine ⟨p * z, mul_ne_zero (h0 p hp') hz, ?_⟩
        rw [hcone p hp' _ (by rw [mul_div_cancel_left₀ _ (h0 p hp')]; exact hcC hzs),
          mul_div_cancel_left₀ _ (h0 p hp'), e, mul_div_cancel₀ _ (h0 p hp')]
      · push Not at h
        exact ⟨y, hy0, hout y h⟩
  have hsepm : ∀ w ≠ 0, ∀ p ∈ points, ∀ q ∈ points, q ≠ p → 0 ≤ rayFunction m (w / p) →
      rayFunction m (w / q) < 0 := fun w _ p hp' q hq hne h => not_le.1 fun h' =>
    hne (hsep w q hq p hp' (mem_cone_of_rayFunction_nonneg hm (by linarith) h')
      (mem_cone_of_rayFunction_nonneg hm (by linarith) h))
  have hray : ∀ p ∈ points, ∀ w, 0 ≤ rayFunction m (w / p) → Φ w = p * F p (w / p) :=
    fun p hp' w h => hcone p hp' w (mem_cone_of_rayFunction_nonneg hm (by linarith) h)
  -- the radius
  obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 hNeg 0 h0Neg
  have hrad : ∃ ρ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ ε ∧ ∀ p ∈ points, ρ ≤ r p * ‖p‖ := by
    have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ 1 ∧ ρ ≤ ε ∧ ∀ p ∈ points, ρ ≤ r p * ‖p‖ :=
      nhdsWithin_le_nhds ((eventually_le_nhds zero_lt_one).and ((eventually_le_nhds hε).and
        ((eventually_all_finset points).2 fun p hp' =>
          eventually_le_nhds (mul_pos (hr p hp') (norm_pos_iff.2 (h0 p hp'))))))
    obtain ⟨ρ, h, h0'⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨ρ, h0', h⟩
  obtain ⟨ρ, hρ, hρ1, hρε, hρr⟩ := hrad
  have hsmall : ∀ p ∈ points, ∀ w : ℂ, ‖w‖ < ρ → ‖w / p‖ < r p := fun p hp' w hw => by
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 (h0 p hp'))]
    exact hw.trans_le (hρr p hp')
  have hder : ∀ p ∈ points, ∀ w ≠ 0,
      HasFDerivAt (fun z => p * F p (z / p))
        (p • (fderiv ℝ (F p) (w / p)).comp (p⁻¹ • ContinuousLinearMap.id ℝ ℂ)) w := by
    intro p hp' w hw
    have h1 : HasFDerivAt (fun z : ℂ => z / p) (p⁻¹ • ContinuousLinearMap.id ℝ ℂ) w := by
      simpa [div_eq_mul_inv] using (hasFDerivAt_id w).mul_const p⁻¹
    exact ((((hF p hp').contDiffAt _ (div_ne_zero hw (h0 p hp'))).differentiableAt
      (by simp)).hasFDerivAt.comp w h1).const_mul p
  -- the box about a sector
  have hsecbox : ∀ {ζ : ℂ}, ζ ∈ sector c U → ζ.re ∈ Icc 0 U ∧ |ζ.im| ≤ c * ζ.re :=
    fun hz => ⟨⟨hz.1.le, hz.2.1.le⟩, hz.2.2.le⟩
  have haxis : ∀ w ≠ 0, Φ =ᶠ[𝓝 w] id ∨
      ∃ p ∈ points, w ∈ O p ∧ Φ w ∈ O p ∧ ∃ t : ℝ, 0 < t ∧ fderiv ℝ Φ w p = t • p := by
    intro w hw
    by_cases h : ∃ p ∈ points, (w / p).re ∈ Icc 0 U ∧ |(w / p).im| ≤ c * (w / p).re
    swap
    · push Not at h
      refine .inl ?_
      have : ∀ p ∈ points, ∀ᶠ z in 𝓝 w, z / p ∉ sector c U := fun p hp' => by
        have hcl : IsClosed {z : ℂ | (z / p).re ∈ Icc 0 U ∧ |(z / p).im| ≤ c * (z / p).re} :=
          (isClosed_Icc.preimage (Complex.continuous_re.comp (continuous_id.div_const p))).inter
            (isClosed_le (f := fun z : ℂ => |(z / p).im|) (g := fun z : ℂ => c * (z / p).re)
              (by fun_prop) (by fun_prop))
        filter_upwards [hcl.isOpen_compl.mem_nhds fun hm' => (h p hp' hm'.1).not_ge hm'.2]
          with z hz hzs using hz (hsecbox hzs)
      filter_upwards [(eventually_all_finset points).2 this] with z hz using hout z hz
    obtain ⟨p, hp', hre, him⟩ := h
    have hne : w / p ≠ 0 := div_ne_zero hw (h0 p hp')
    have hre0 : 0 < (w / p).re := hre.1.lt_of_ne fun e => hne <| Complex.ext e.symm <|
      abs_nonpos_iff.1 (him.trans_eq (by rw [← e, mul_zero]))
    have hcC' : w / p ∈ cone C :=
      ⟨hre0, him.trans_lt (mul_lt_mul_of_pos_right (by linarith) hre0)⟩
    refine .inr ⟨p, hp', ?_, ?_, ?_⟩
    · simpa [mul_div_cancel₀ _ (h0 p hp')] using hηO p hp' (w / p) hre him
    · rw [hcone p hp' w hcC']
      obtain ⟨hre', him'⟩ : (F p (w / p)).re ∈ Icc 0 U ∧ |(F p (w / p)).im| ≤ c *
        (F p (w / p)).re :=
        if hs : w / p ∈ sector c U then hsecbox (hsec p hp' _ hne hs)
        else ((hF p hp').eq_self _ hs).symm ▸ ⟨hre, him⟩
      exact hηO p hp' _ hre' him'
    · obtain ⟨t, ht, hte⟩ := (hF p hp').axis _ hne
      refine ⟨t, ht, ?_⟩
      have hopen : IsOpen {z : ℂ | z / p ∈ cone C} :=
        ((isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im)
            (continuous_const.mul Complex.continuous_re))).preimage (continuous_id.div_const p)
      rw [Filter.EventuallyEq.fderiv_eq (f := fun z => p * F p (z / p))
          (by filter_upwards [hopen.mem_nhds hcC'] with z hz using hcone p hp' z hz),
        (hder p hp' w hw).fderiv]
      simp [h0 p hp', hte, Complex.real_smul, mul_comm]
  have hpush : ∀ p ∈ points, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∃ t : ℝ, 1 < t ∧ Φ (s • p) = t • p ∧ segment ℝ p (t • p) ⊆ O p := by
    intro p hp' s hs
    have hq : s • p / p = (s : ℂ) := by rw [Complex.real_smul, mul_div_cancel_right₀ _ (h0 p hp')]
    have hsecs : ((s : ℝ) : ℂ) ∈ sector c U :=
      ⟨by simpa using hs.1, by simpa [U] using hs.2.trans_lt (lt_add_of_pos_right 1 hη),
        by simpa using mul_pos hη hs.1⟩
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.1.ne'
    obtain ⟨h1, h2, -⟩ := hsec p hp' _ hs0 hsecs
    have hreal : F p s = ((F p s).re : ℂ) :=
      Complex.ext (by simp) (by rw [(hF p hp').im_eq]; simp)
    have ht1 : 1 < (F p s).re := not_le.1 fun h =>
      (hF p hp').bijOn.mapsTo (show (s : ℂ) ∈ ({0}ᶜ : Set ℂ) from hs0)
        ⟨_, ⟨h1.le, h⟩, hreal.symm⟩
    refine ⟨(F p s).re, ht1, ?_, ?_⟩
    · rw [hcone p hp' _ (hq.symm ▸ hcC hsecs), hq, Complex.real_smul, mul_comm, ← hreal]
    · rw [segment_eq_image]
      rintro _ ⟨a, ha, rfl⟩
      have e : (1 - a) • p + a • (F p s).re • p = p * ((1 - a + a * (F p s).re : ℝ) : ℂ) := by
        simp only [Complex.real_smul]; push_cast; ring
      beta_reduce
      rw [e]
      refine hηO p hp' _ ⟨by simpa using by nlinarith [ha.1, ha.2], ?_⟩ ?_
      · simp only [Complex.ofReal_re]
        nlinarith [ha.1, ha.2, h2]
      · simpa using mul_nonneg hη.le (by nlinarith [ha.1, ha.2] : 0 ≤ 1 - a + a * (F p s).re)
  refine ⟨m, hm, ρ, hρ, hρ1, Φ, ⟨fun w hw => ?_, fun w hw => ?_, hbij, fun w hw => ?_, hsepm,
    fun w hw p hp' h => ?_, haxis, hpush, fun p hp' => ?_, fun w hw hwρ h => ?_,
    fun w hw hwρ h => ?_, fun w hw hwρ h => ?_⟩⟩
  · rcases hloc w hw with ⟨p, hp', -, e⟩ | e
    · exact (contDiffAt_const.mul (((hF p hp').contDiffAt _ (div_ne_zero hw (h0 p hp'))).comp w
        (contDiffAt_id.mul contDiffAt_const))).congr_of_eventuallyEq e
    · exact contDiffAt_id.congr_of_eventuallyEq e
  · rcases hloc w hw with ⟨p, hp', -, e⟩ | e
    · rw [e.fderiv_eq, (hder p hp' w hw).fderiv]
      have h1 : Bijective fun z : ℂ => p⁻¹ * z :=
        (Equiv.mulLeft₀ p⁻¹ (inv_ne_zero (h0 p hp'))).bijective
      have h2 : Bijective fun z : ℂ => p * z := (Equiv.mulLeft₀ p (h0 p hp')).bijective
      refine (congrArg Bijective (funext fun z => ?_)).mp
        ((h2.comp ((hF p hp').bijective_fderiv _ (div_ne_zero hw (h0 p hp')))).comp h1)
      simp
    · rw [e.fderiv_eq, fderiv_id]
      exact bijective_id
  · refine hout w fun p hp' hs => ?_
    obtain ⟨h1, h2, h3⟩ := hs
    have hn := Complex.norm_le_abs_re_add_abs_im (w / p)
    rw [abs_of_pos h1, norm_div, div_le_iff₀ (norm_pos_iff.2 (h0 p hp'))] at hn
    have h4 := hηsmall p hp'
    have hpp : 0 < ‖p‖ := norm_pos_iff.2 (h0 p hp')
    simp only [c] at h3
    simp only [U] at h2
    have h5 : (w / p).re + |(w / p).im| ≤ (1 + η) * (1 + η) := by nlinarith
    nlinarith
  · rw [hray p hp' w h, mul_div_cancel_left₀ _ (h0 p hp'), (hF p hp').im_eq]
  · have h1 : Tendsto (fun w : ℂ => w / p) (𝓝[{w | w ≠ 0 ∧ rayFunction m (w / p) = 0}] 0)
        (𝓝[{ζ | ζ ≠ 0 ∧ rayFunction m ζ = 0}] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨Tendsto.mono_left
        ((continuous_id.div_const p).tendsto' _ _ (zero_div p)) nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz => ⟨div_ne_zero hz.1 (h0 p hp'), hz.2⟩⟩
    have h2 : Tendsto (fun w => p * F p (w / p)) (𝓝[{w | w ≠ 0 ∧ rayFunction m (w / p) = 0}] 0)
        (𝓝 p) := by
      simpa using ((hF p hp').tendsto_one.comp h1).const_mul p
    exact h2.congr' (eventually_nhdsWithin_of_forall fun z hz => (hray p hp' z hz.2.ge).symm)
  · by_cases h' : ∃ p ∈ points, 0 ≤ rayFunction m (w / p)
    · obtain ⟨p, hp', hge⟩ := h'
      obtain ⟨P, hP, e⟩ := starFunction_sign (hsepm w hw) hp' hge
      rw [e, mul_pos_iff_of_pos_left hP] at h
      rw [hray p hp' w hge]
      exact (hF p hp').pos _ (div_ne_zero hw (h0 p hp')) (hsmall p hp' w hwρ) h
    · push Not at h'
      exact absurd h (starFunction_neg h').not_gt
  · obtain ⟨p, hp', hge⟩ : ∃ p ∈ points, 0 ≤ rayFunction m (w / p) := by
      by_contra! h'
      exact (starFunction_neg h').ne h
    obtain ⟨P, hP, e⟩ := starFunction_sign (hsepm w hw) hp' hge
    rw [e, mul_eq_zero, or_iff_right hP.ne'] at h
    obtain ⟨hV', hH', hpos⟩ := (hF p hp').zero _ (div_ne_zero hw (h0 p hp'))
      (hsmall p hp' w hwρ) h
    rw [hray p hp' w hge]
    refine ⟨hV', hH', p, ?_, ?_⟩
    · have him : (w / p).im ≠ 0 := fun hi => by
        have hre : 0 < (w / p).re :=
          not_le.1 fun h' => (rayFunction_neg_of_re_nonpos m h').ne h
        have := (rayFunction_sign hm hre).2.1 h
        rw [hi, abs_zero] at this
        exact (mul_pos hm hre).ne this
      have hev : starFunction m points =ᶠ[𝓝 w] fun z =>
          (-∏ q ∈ points.erase p, -rayFunction m (z / q)) * -rayFunction m (z / p) := by
        refine Eventually.of_forall fun z => ?_
        rw [starFunction, ← Finset.prod_erase_mul _ _ hp']
        ring
      have hdiv : ∀ q ∈ points, HasFDerivAt (fun z => rayFunction m (z / q))
          ((fderiv ℝ (rayFunction m) (w / q)).comp (q⁻¹ • ContinuousLinearMap.id ℝ ℂ)) w := by
        intro q hq
        have h1 : HasFDerivAt (fun z : ℂ => z / q) (q⁻¹ • ContinuousLinearMap.id ℝ ℂ) w := by
          simpa [div_eq_mul_inv] using (hasFDerivAt_id w).mul_const q⁻¹
        exact HasFDerivAt.comp (g := rayFunction m) w
          ((contDiffAt_rayFunction m (div_ne_zero hw (h0 q hq))).differentiableAt
            (by simp)).hasFDerivAt h1
      have hprod : DifferentiableAt ℝ
          (fun z => -∏ q ∈ points.erase p, -rayFunction m (z / q)) w :=
        ((contDiffAt_prod (n := 1) fun q hq => ((contDiffAt_rayFunction m (div_ne_zero hw
          (h0 q (Finset.mem_of_mem_erase hq)))).of_le (by simp)).comp w
            (contDiffAt_id.mul contDiffAt_const) |>.neg).differentiableAt (by simp)).neg
      have hn : HasFDerivAt (fun z => -rayFunction m (z / p))
          (-(fderiv ℝ (rayFunction m) (w / p)).comp (p⁻¹ • ContinuousLinearMap.id ℝ ℂ)) w :=
        (hdiv p hp').neg
      rw [hev.fderiv_eq, fderiv_fun_mul hprod hn.differentiableAt, hn.fderiv]
      simp only [h, neg_zero, zero_smul, add_zero, smul_apply, neg_apply,
        ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.coe_id', id_eq,
        smul_eq_mul, inv_mul_cancel₀ (h0 p hp'), neg_mul_neg]
      exact mul_pos (Finset.prod_pos fun q hq => neg_pos.2 (hsepm w hw p hp' q
        (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq) hge))
        (fderiv_rayFunction_one_pos m him)
    · have hmul : HasFDerivAt (fun z : ℂ => p * z) (p • ContinuousLinearMap.id ℝ ℂ)
          (F p (w / p)) := (hasFDerivAt_id _).const_mul p
      have hh : HasFDerivAt H (fderiv ℝ H (p * F p (w / p))) (p * F p (w / p)) :=
        ((hH.contDiffAt (hV.mem_nhds hV')).differentiableAt (by simp)).hasFDerivAt
      have hcomp : HasFDerivAt (fun z => H (p * z))
          ((fderiv ℝ H (p * F p (w / p))).comp (p • ContinuousLinearMap.id ℝ ℂ)) (F p (w / p)) :=
        hh.comp _ hmul
      rw [hcomp.fderiv] at hpos
      have hd' : fderiv ℝ Φ w = fderiv ℝ (fun z => p * F p (z / p)) w := by
        rcases hloc w hw with ⟨q, hq, hq', e'⟩ | e'
        · obtain rfl := hsep w p hp' q hq
            (mem_cone_of_rayFunction_nonneg hm (by linarith) hge) hq'
          exact e'.fderiv_eq
        · have hopen : IsOpen {z : ℂ | z / p ∈ cone C} :=
            ((isOpen_lt continuous_const Complex.continuous_re).inter
              (isOpen_lt (continuous_abs.comp Complex.continuous_im)
                (continuous_const.mul Complex.continuous_re))).preimage (continuous_id.div_const p)
          refine Filter.EventuallyEq.fderiv_eq ?_
          filter_upwards [hopen.mem_nhds
            (mem_cone_of_rayFunction_nonneg hm (by linarith) hge)] with z hz
          exact hcone p hp' z hz
      rw [hd', (hder p hp' w hw).fderiv]
      simpa [h0 p hp'] using hpos
  · by_cases h' : ∃ p ∈ points, 0 ≤ rayFunction m (w / p)
    · obtain ⟨p, hp', hge⟩ := h'
      obtain ⟨P, hP, e⟩ := starFunction_sign (hsepm w hw) hp' hge
      exact absurd h (not_lt.2 (e ▸ mul_nonneg hP.le hge))
    · push Not at h'
      rcases hmem w with ⟨p, hp', -, e⟩ | ⟨-, e⟩ <;> rw [e]
      · exact (hF p hp').neg _ (div_ne_zero hw (h0 p hp')) (hsmall p hp' w hwρ) (h' p hp')
      · exact .inl (hεN (mem_ball_zero_iff.2 (hwρ.trans_le hρε)))

end Canon.StarPush

end
