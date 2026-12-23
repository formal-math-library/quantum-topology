import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.CriticalLevels.Finger
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.CriticalLevels.SlideMove
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.FingerValue
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.GraphSlice
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.RegularLevels

/-!
# Crossing a standard critical level

A standard critical point is lifted, so that its old level is transversal; a slab there straightens
the other strands; then the critical point returns as a narrow finger. So the lines on either side
of the only critical level of a strip have one value.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The turn of the finger of width `ρ` and rate `k` near zero, and of a parabola away from it. -/
def crossingTurn (r ρ κ k u : ℝ) : ℝ :=
  (1 - centreBump r u) * (κ * u) + centreBump r u * (4 * turnWidth (2 * (k * u)) * ρ)

/-- Near zero the turn is that of the finger. -/
lemma crossingTurn_eq {r ρ κ k u : ℝ} (hr : 0 < r) (hu : |u| ≤ r / 2) :
    crossingTurn r ρ κ k u = 4 * turnWidth (2 * (k * u)) * ρ := by
  simp [crossingTurn, centreBump_one hr hu]

/-- Away from zero the turn is linear. -/
lemma crossingTurn_of_le {r ρ κ k u : ℝ} (hr : 0 < r) (hu : r ≤ |u|) :
    crossingTurn r ρ κ k u = κ * u := by
  simp [crossingTurn, centreBump_zero hr hu]

/-- The turn is small. -/
lemma abs_crossingTurn_le {r ρ : ℝ} (hρ : 0 ≤ ρ) (κ k u : ℝ) :
    |crossingTurn r ρ κ k u| ≤ |κ * u| + ρ := by
  obtain ⟨h₀, h₁⟩ := centreBump_mem r u
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h₁)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  · rw [abs_mul, abs_of_nonneg h₀]
    refine (mul_le_of_le_one_left (abs_nonneg _) h₁).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hρ, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact mul_le_of_le_one_left hρ (by linarith [abs_turnWidth_le (2 * (k * u))])

/-- The turn gives an upright finger profile over a parabola. -/
lemma isFingerProfile_crossing {η a κ c r ρ k : ℝ} (ha : a ≠ 0) (hκ : κ ≠ 0) (hr : 0 < r)
    (hρ : 0 < ρ) (hk : 0 < κ * k) (τ₀ : ℝ) : IsFingerProfile η a κ (fun u => c + a * u ^ 2)
      (crossingTurn r ρ κ k) fun u => τ₀ * centreBump r u := by
  have H := isFingerProfile_standard ((c, 0) : ℝ × ℂ) ha hκ η
  have hd : ContDiff ℝ ∞ (fun u => 4 * turnWidth (2 * (k * u)) * ρ) :=
    (contDiff_const.mul (contDiff_turnWidth.comp
      (contDiff_const.mul (contDiff_const.mul contDiff_id)))).mul contDiff_const
  have hpos : ∀ u : ℝ, u ≠ 0 → 0 < κ * u * turnWidth (2 * (k * u)) := fun u hu => by
    rcases lt_or_gt_of_ne (show 2 * (k * u) ≠ 0 by
      simpa using And.intro (right_ne_zero_of_mul hk.ne') hu) with h | h
    · have : κ * u < 0 := by nlinarith [mul_pos hk (sq_pos_of_ne_zero hu)]
      exact mul_pos_of_neg_of_neg this (turnWidth_neg h)
    · have : 0 < κ * u := by nlinarith [mul_pos hk (sq_pos_of_ne_zero hu)]
      exact mul_pos this (turnWidth_pos h)
  refine ⟨H.contDiff_level, ((contDiff_const.sub (contDiff_centreBump r)).mul
    (contDiff_const.mul contDiff_id)).add ((contDiff_centreBump r).mul hd),
    contDiff_const.mul (contDiff_centreBump r), H.slope, H.slope_zero, fun u hu hu0 => ?_,
    by simp [crossingTurn, turnWidth_zero], ?_⟩
  · obtain ⟨h₀, h₁⟩ := centreBump_mem r u
    have h₂ : 0 < (κ * u) ^ 2 := by positivity
    have h₃ : 0 < κ * u * turnWidth (2 * (k * u)) * (4 * ρ) := mul_pos (hpos u hu0) (by positivity)
    have he : κ * u * crossingTurn r ρ κ k u = (1 - centreBump r u) * (κ * u) ^ 2 +
        centreBump r u * (κ * u * turnWidth (2 * (k * u)) * (4 * ρ)) := by
      simp only [crossingTurn]; ring
    rw [he]
    rcases h₀.eq_or_lt with h | h
    · simpa [← h] using h₂
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h₁) h₂.le) (mul_pos h h₃)
  · have hev : crossingTurn r ρ κ k =ᶠ[𝓝 0] fun u => 4 * turnWidth (2 * (k * u)) * ρ :=
      ((isOpen_lt continuous_abs continuous_const).eventually_mem
        (show |(0 : ℝ)| < r / 2 by simpa using half_pos hr)).mono fun u hu =>
          crossingTurn_eq hr (le_of_lt hu)
    have ht : HasDerivAt turnWidth (1 / 2) (2 * (k * 0)) := by
      simpa using hasDerivAt_turnWidth_zero
    have hd : HasDerivAt (fun u => 4 * turnWidth (2 * (k * u)) * ρ)
        (4 * (1 / 2 * (2 * (k * 1))) * ρ) 0 :=
      ((HasDerivAt.comp (h₂ := turnWidth) (h := fun y => 2 * (k * y)) (0 : ℝ) ht
        (((hasDerivAt_id' (0 : ℝ)).const_mul k).const_mul 2)).const_mul 4).mul_const ρ
    rw [hev.deriv_eq, hd.deriv]
    nlinarith [mul_pos hk hρ]

/-- A height near `h` and a width keep off finitely many heights. -/
lemma exists_free_height {N : ℕ} (T : Fin N → ℝ) (h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ ρ : ℝ, |τ| ≤ ε ∧ 0 < ρ ∧ ρ ≤ ε ∧ ∀ j, T j ∉ Icc (h + τ - 2 * ρ) (h + τ + 2 * ρ) := by
  obtain ⟨τ, hτ, hn⟩ := ((Ioo_infinite (neg_lt_self hε)).sdiff
    (Set.finite_range fun j => T j - h)).nonempty
  have hsep : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ j, 2 * ρ < |T j - (h + τ)| :=
    eventually_all.2 fun j => eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds (by
        have : T j - (h + τ) ≠ 0 := fun e => hn ⟨j, by linarith⟩
        simpa using abs_pos.2 this)))
  obtain ⟨ρ, hρ, hρε, hj⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hε)).and hsep)).exists
  refine ⟨τ, ρ, abs_le.2 ⟨hτ.1.le, hτ.2.le⟩, hρ, hρε, fun j hm => (hj j).not_ge ?_⟩
  exact abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {γ : Strands F n m}

/-- Straight strands and a finger are upright at different heights at every level. -/
lemma isAdmissibleAt_finger {b : LevelBand F} (hT : IsTangle γ) {a c m₀ x : ℝ} (hx : x ∈ Icc a c)
    (htr : IsTransverseAt b x γ) {N : ℕ} {w ρ : ℝ} {p : ℂ} {δ : ℤˣ} {τ : Fin N → ℂ}
    (hwin : IsWindow ρ p τ)
    (hloc : ∀ k, ∀ s ∈ times k, (γ k s).proj.1 ∈ b.strip a c → b.coords (γ k s) ∈
      uprightPart a c fun z => fingerPlaces w ρ p δ τ (z - m₀)) : IsAdmissibleAt b x γ := by
  have key : ∀ k, ∀ s ∈ times k, (γ k s).proj.1 ∈ b.strip x x →
      ∃ P ∈ fingerPlaces w ρ p δ τ (x - m₀), b.coords (γ k s) = ((x, P), (0, Complex.I)) := by
    intro k s hs hm
    obtain ⟨z, -, P, hP, he⟩ := hloc k s hs (b.strip_mono hx.1 hx.2 hm)
    have hz : z = x := by
      have := congrArg (fun e => e.1.1) he
      obtain ⟨h₁, h₂⟩ := (b.mem_strip.1 hm).2
      exact this.symm.trans (le_antisymm h₂ h₁)
    exact ⟨P, hz ▸ hP, hz ▸ he⟩
  refine ⟨htr, fun k s hs hm => ?_, fun k k' s hs s' hs' hm hm' e => ?_⟩
  · obtain ⟨P, -, he⟩ := key k s hs hm
    rw [← b.point_coords (b.strip_subset_range _ _ hm), he]
    exact (b.vertical_point_iff _ _).2 (by simp)
  · obtain ⟨P, hP, he⟩ := key k s hs hm
    obtain ⟨P', hP', he'⟩ := key k' s' hs' hm'
    have hh : P.im = P'.im := by
      rw [← b.point_coords (b.strip_subset_range _ _ hm),
        ← b.point_coords (b.strip_subset_range _ _ hm'), he, he'] at e
      exact e
    refine sameTime_of_place_eq hT hs hs' hm hm' ?_
    rw [he, he']
    have hfin : ∀ u : ℝ, (p + (4 * turnWidth u * ρ : ℝ) * (1 - Complex.I)).im ∈
        Icc (p.im - 2 * ρ) (p.im + 2 * ρ) := fun u => by
      obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_turnWidth_le u)
      have := hwin.radius_pos
      simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, Complex.one_im,
        Complex.I_im]
      constructor <;> nlinarith
    rcases hP with ⟨j, rfl⟩ | ⟨u, hu, rfl⟩ <;> rcases hP' with ⟨j', rfl⟩ | ⟨u', hu', rfl⟩
    · exact congrArg τ (hwin.heights hh)
    · exact absurd (hh ▸ hfin (2 * u')) (hwin.outside j)
    · exact absurd (hh ▸ hfin (2 * u)) (hwin.outside j')
    · have ht : turnWidth (2 * u) = turnWidth (2 * u') := by
        have := hwin.radius_pos
        simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, Complex.one_im,
          Complex.I_im] at hh
        nlinarith
      rw [ht]

variable {ι : Type*} [Finite ι] [DecidableEq ι] {B : ι → LevelBand F} {V : Type*}
  {hb : Pairwise (Disjoint on fun e => (B e).range)} {v : StatedTangle F → V} {e : ι} {y y' : ℝ}
  {σ : Fin m × Bool → ℤˣ}

variable {k₀ : Fin n ⊕ Fin m} {s₀ a κ : ℝ}

/-- **Crossing a standard critical level**: if the only critical time between two lines is a
standard critical point, the lines have one value. -/
theorem lineValue_eq_of_standard (hP : IsStepInvariant B v) (hS : IsSliceInvariant B v)
    (hT : IsTangle γ) (hA : IsAdmissible B (lineLevels e y) γ)
    (hA' : IsAdmissible B (lineLevels e y') γ) (ha : a ≠ 0) (hκ : κ ≠ 0)
    (hst : IsStandardAt (B e) γ k₀ s₀ a κ)
    (hcrit : critTimes (B e) y y' γ = {(k₀, s₀)}) :
    lineValue hb v e y hT σ = lineValue hb v e y' hT σ := by
  have hz : (k₀, s₀) ∈ critTimes (B e) y y' γ := hcrit ▸ rfl
  have hlev := strandLevel_mem_Ioo hT hA hA' hz
  set c := strandLevel (B e) (γ k₀) s₀
  obtain ⟨η, R, hR, W, hf⟩ := hst.exists_window hT
    (Icc_subset_times k₀ (Ico_subset_Icc_self hz.1)) ((B e).strip_subset_range _ _ hz.2.1)
    (half_pos (lt_min (sub_pos.2 hlev.1) (sub_pos.2 hlev.2)))
  set q := ((B e).coords (γ k₀ s₀)).1
  have hqc : q.1 = c := rfl
  have hy : y < q.1 - R := by linarith [min_le_left (c - y) (y' - c), hlev.1]
  have hy' : q.1 + R < y' := by linarith [min_le_right (c - y) (y' - c), hlev.2]
  have hR0 := W.radius_pos
  obtain ⟨r, hr, hrη, hball⟩ : ∃ r > (0 : ℝ), r < η ∧ ∀ u, |u| < r →
      dist (standardCurve q a κ u).1 q ≤ R / 4 := by
    have hc : ContinuousAt (fun u => (standardCurve q a κ u).1) 0 :=
      (isFingerProfile_standard q ha hκ η).contDiff_curve.continuous.continuousAt.fst
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 ((hc.dist continuousAt_const).eventually
      (gt_mem_nhds (show dist (standardCurve q a κ 0).1 q < R / 4 by
        simpa [standardCurve_zero] using by linarith)))
    exact ⟨min r (η / 2), lt_min hr (half_pos W.pos),
      (min_le_right _ _).trans_lt (half_lt_self W.pos), fun u hu =>
        (h (y := u) (by rw [Real.dist_eq, sub_zero]; exact hu.trans_le (min_le_left _ _))).le⟩
  -- the apex is lifted
  obtain ⟨ε₀, hε₀, hprof⟩ := exists_lift_profile (c := q.1) ha hκ hr
  obtain ⟨t, ht0, htε, htR⟩ : ∃ t > (0 : ℝ), |a * t| ≤ ε₀ ∧ |a * t| ≤ R / 4 := by
    refine ⟨min ε₀ (R / 4) / |a|, by positivity, ?_, ?_⟩ <;>
    · rw [abs_mul, abs_div, abs_abs, abs_of_pos (lt_min hε₀ (by linarith)),
        mul_div_cancel₀ _ (abs_ne_zero.2 ha)]
      first | exact min_le_left _ _ | exact min_le_right _ _
  set h₁ := fun u => q.1 + a * u ^ 2 + a * t * centreBump r u with hh₁
  have hgap : ∀ u, |a| * min t ((r / 2) ^ 2) ≤ |h₁ u - c| := fun u => by
    rw [show h₁ u - c = a * (u ^ 2 + t * centreBump r u) by simp only [hh₁, hqc]; ring, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
    rw [abs_of_nonneg (add_nonneg (sq_nonneg u) (mul_nonneg ht0.le (centreBump_mem r u).1))]
    rcases le_or_gt |u| (r / 2) with h | h
    · rw [centreBump_one hr h]
      linarith [min_le_left t ((r / 2) ^ 2), sq_nonneg u]
    · have : (r / 2) ^ 2 ≤ u ^ 2 := by
        rw [sq_le_sq, abs_of_pos (half_pos hr)]; exact h.le
      linarith [min_le_right t ((r / 2) ^ 2), mul_nonneg ht0.le (centreBump_mem r u).1]
  have hg₀ : 0 < |a| * min t ((r / 2) ^ 2) := by positivity
  have hfirst : ∀ u, |u| < r → |a * u ^ 2| ≤ R / 4 ∧
      ‖(κ * u) • (1 - Complex.I)‖ ≤ R / 4 := fun u hu => by
    have := hball u hu
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, dist_eq_norm] at this
    simpa [standardCurve, fingerCurve] using this
  have hold : ∀ u, |u| < r → dist (fingerCurve h₁ (fun u => κ * u) 0 q.2 u).1 q ≤ R := fun u hu =>
    max_le (by
      show dist (h₁ u) q.1 ≤ R
      rw [Real.dist_eq, show h₁ u - q.1 = a * u ^ 2 + a * t * centreBump r u by
        simp only [hh₁]; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (a * t), abs_of_nonneg (centreBump_mem r u).1]
      nlinarith [(hfirst u hu).1, htR, (centreBump_mem r u).2, (centreBump_mem r u).1,
        abs_nonneg (a * t)]) (by
      rw [dist_eq_norm]
      simpa [fingerCurve] using (hfirst u hu).2.trans (by linarith))
  obtain ⟨δ₁, K₁, W₁, hf₁, -⟩ := exists_keepsLines_finger (hb := hb) (σ := σ) hP hT hA hA' W hy hy'
    hz hf (isFingerProfile_standard q ha hκ η) (hprof (a * t) htε η) hrη
    (fun u _ hu => ⟨by simp [centreBump_zero hr hu], rfl, rfl⟩)
    (fun u hu => (hball u hu).trans (by linarith)) hold (by rw [deriv_deriv_lifted hr]; simpa)
  have h0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨neg_lt_zero.2 W.pos, W.pos⟩
  have hwin₁ : ∀ {k s}, InWindow k₀ s₀ η k s →
      |a| * min t ((r / 2) ^ 2) ≤ |strandLevel (B e) (δ₁ k) s - c| := fun {k s} hw => by
    obtain ⟨u, hu, hst'⟩ := hw
    rw [strandLevel, K₁.isTangle.eq_of_sameTime hst']
    have := congrArg (fun z => z.1.1) (hf₁ hu)
    simp only [windowCurve, fingerCurve] at this
    rw [this]
    exact hgap u
  -- a slab at the old level straightens the other strands
  have htr : IsTransverseAt (B e) c δ₁ :=
    K₁.isTangle.isTransverseAt_of_critTimes ⟨hlev.1.le, hlev.2.le⟩ fun z hz' he => by
      rw [K₁.crit, hcrit] at hz'
      obtain rfl : z = (k₀, s₀) := hz'
      have := hwin₁ (k := k₀) (s := s₀) ⟨0, h0, by simpa using SameTime.refl k₀ s₀⟩
      rw [he, sub_self, abs_zero] at this
      linarith
  obtain ⟨D, hband, hcentre, hwidth, hsub, hgoodev⟩ := exists_slab_subset (U := (univ : Set ℝ))
    isOpen_univ (G := fun k (x : ℝ × ℝ) => δ₁ k x.2) K₁.isTangle.contMDiffOn_family
    (fun _ _ => K₁.isTangle) (x₀ := 0) (mem_univ _) htr
    (ε := min (|a| * min t ((r / 2) ^ 2) / 2) (R / 2)) (by positivity)
    (W := fun _ => {P | R < dist P q.2}) fun k s hs hm => by
      refine (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
        (show R < dist _ q.2 from lt_of_not_ge fun hle => ?_)
      have hl : strandLevel (B e) (δ₁ k) s = c :=
        le_antisymm ((B e).mem_strip.1 hm).2.2 ((B e).mem_strip.1 hm).2.1
      have := hwin₁ (W₁.separated k s hs ((B e).strip_subset_range _ _ hm) (max_le (by
        show dist (strandLevel (B e) (δ₁ k) s) q.1 ≤ R
        rw [hl, hqc, dist_self]; exact hR0.le) hle))
      rw [hl, sub_self, abs_zero] at this
      linarith
  have hwg : D.width < |a| * min t ((r / 2) ^ 2) :=
    (hwidth.trans (min_le_left _ _)).trans_lt (half_lt_self hg₀)
  have hwR : D.width ≤ R / 2 := hwidth.trans (min_le_right _ _)
  have hgood : D.IsGood δ₁ := hgoodev.self_of_nhds
  have hregion : D.region = (B e).strip (c - D.width) (c + D.width) := by
    rw [Slab.region, hband, hcentre]
  have hd : Pairwise (Disjoint on fun _ : Unit => D.region) :=
    fun i j hij => absurd (Subsingleton.elim i j) hij
  have hoff : ∀ {k s}, InWindow k₀ s₀ η k s → (δ₁ k s).proj.1 ∉ D.region := fun {k s} hw hm => by
    rw [hregion] at hm
    obtain ⟨h₁, h₂⟩ := ((B e).mem_strip.1 hm).2
    have he : strandLevel (B e) (δ₁ k) s = (B e).level (δ₁ k s).proj.1 := rfl
    exact absurd ((hwin₁ hw).trans (abs_le.2 (show -D.width ≤ strandLevel (B e) (δ₁ k) s - c ∧
      strandLevel (B e) (δ₁ k) s - c ≤ D.width from ⟨by linarith, by linarith⟩))) (not_le.2 hwg)
  set δ₂ := slidStrands D δ₁
  obtain ⟨K₂, -⟩ := keepsLines_slidStrands (hb := hb) (σ := σ) hP K₁.isTangle K₁.lower_adm
    K₁.upper_adm hband hgood (by rw [hcentre]; linarith) (by rw [hcentre]; linarith)
  have hcases : ∀ k, ∀ s ∈ times k, ((δ₁ k s).proj.1 ∉ D.region ∧ δ₂ k s = δ₁ k s) ∨
      ∃ j, (δ₁ k s).proj.1 ∈ D.region ∧ ((B e).coords (δ₁ k s)).1.2 ∈ D.gate j ∧
        (B e).coords (δ₂ k s) = D.slidCoords 1 j ((B e).coords (δ₁ k s))
          (coordVelocity (B e) (δ₁ k) s) := fun k s hs => by
    rcases slide_cases hd (l := fun _ => (1 : ℝ)) (fun _ => hgood) hs with
      ⟨hn, he⟩ | ⟨⟨⟩, j, hk, hj, he⟩
    · exact .inl ⟨hn (), he⟩
    · refine .inr ⟨j, hk, hband ▸ hj.1, ?_⟩
      rw [show δ₂ k s = _ from he, ← hband, D.coords_slidBy]
  have hwinEq : ∀ {k s}, s ∈ times k → InWindow k₀ s₀ η k s → δ₂ k s = δ₁ k s :=
    fun {k s} hs hw => by
      rcases hcases k s hs with ⟨-, he⟩ | ⟨j, hk, -⟩
      exacts [he, absurd hk (hoff hw)]
  have htime : ∀ u ∈ Icc (-η) η, s₀ + u ∈ times k₀ := fun u hu =>
    innerTimes_subset_times _ (W₁.mem u hu).1
  have W₂ : IsWindowAt (B e) δ₂ k₀ s₀ η q R := by
    refine ⟨W₁.pos, W₁.lt_half, W₁.radius_pos, fun u hu => ⟨(W₁.mem u hu).1, ?_⟩, W₁.height,
      fun k s hs hr' hd' => ?_⟩
    · rw [← hband]
      exact (slidStrands_level hgood (htime u hu)).1.2 (hband.symm ▸ (W₁.mem u hu).2)
    · rcases hcases k s hs with ⟨-, he⟩ | ⟨j, -, hj, he⟩
      · rw [he] at hr' hd'
        exact W₁.separated k s hs hr' hd'
      · exfalso
        obtain ⟨k', s', -, -, hW'⟩ := hsub j
        have hmem : ((B e).coords (δ₂ k s)).1.2 ∈ D.gate j := by
          rw [he]
          exact slidePlace_mem (D.convex_gate j) (D.cutoff_mul_mem ⟨zero_le_one, le_rfl⟩ _)
            (D.target_mem j) hj
        exact (show R < dist _ q.2 from hW' hmem).not_ge (level_mem_of_dist_le hd').2
  have hf₂ : EqOn (windowCurve (B e) δ₂ k₀ s₀) (fingerCurve h₁ (fun u => κ * u) 0 q.2)
      (Ioo (-η) η) := fun u hu => by
    rw [windowCurve, hwinEq (htime u (Ioo_subset_Icc_self hu)) ⟨u, hu, .refl _ _⟩]
    exact hf₁ hu
  have hc₂ : critTimes (B e) y y' δ₂ = {(k₀, s₀)} := K₂.crit.trans (K₁.crit.trans hcrit)
  -- the finger returns
  obtain ⟨τ₀, ρ, hτ₀, hρ, hρR, hfree⟩ := exists_free_height (fun j => (D.target j).im) q.2.im
    (show 0 < R / 8 by linarith)
  obtain ⟨c₀, hc₀, hfinger⟩ := exists_levelValue_eq_of_finger (hb := hb) (e := e) hP hS
  set L := min (D.width / 2) (|a| * (r / 2) ^ 2 / 2)
  have hL : 0 < L := lt_min (half_pos D.width_pos) (by positivity)
  set w := min (c₀ * L) L
  have hw : 0 < w := lt_min (by positivity) hL
  have hwL : w ≤ L := min_le_right _ _
  have hLD : L ≤ D.width / 2 := min_le_left _ _
  obtain ⟨k, hk, hk2⟩ : ∃ k : ℝ, 0 < κ * k ∧ k ^ 2 = 2 * |a| / w := by
    refine ⟨κ / |κ| * Real.sqrt (2 * |a| / w), ?_, ?_⟩
    · rw [← mul_assoc, ← mul_div_assoc]
      have := mul_self_pos.2 hκ
      positivity
    · rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, sq_abs, div_self (pow_ne_zero 2 hκ),
        one_mul]
  obtain ⟨d, hd'⟩ : ∃ d : ℤˣ, ((d : ℤ) : ℝ) * |a| = a := by
    rcases le_or_gt 0 a with h | h
    · exact ⟨1, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by simp [abs_of_neg h]⟩
  have hquad : ∀ u : ℝ, ((d : ℤ) : ℝ) * w * ((k * u) ^ 2 / 2) = a * u ^ 2 := fun u => by
    rw [mul_pow, hk2]
    field_simp
    linear_combination u ^ 2 * hd'
  have hk0 : k ≠ 0 := right_ne_zero_of_mul hk.ne'
  set g := crossingTurn r ρ κ k
  set τf := fun u => τ₀ * centreBump r u
  have hnew : ∀ u, |u| < r →
      dist (fingerCurve (fun u => q.1 + a * u ^ 2) g τf q.2 u).1 q ≤ R := fun u hu =>
    max_le (by
      show dist (q.1 + a * u ^ 2) q.1 ≤ R
      rw [Real.dist_eq, add_sub_cancel_left]
      linarith [(hfirst u hu).1]) (by
      show dist (q.2 + τf u • Complex.I + g u • (1 - Complex.I)) q.2 ≤ R
      have h2 : ‖(1 : ℂ) - Complex.I‖ ≤ 2 := (norm_sub_le _ _).trans (by norm_num)
      rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
      have e₁ : |τf u| ≤ R / 8 := by
        rw [abs_mul, abs_of_nonneg (centreBump_mem r u).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (centreBump_mem r u).2).trans hτ₀
      have e₂ := mul_le_mul_of_nonneg_right (abs_crossingTurn_le (r := r) hρ.le κ k u)
        (norm_nonneg ((1 : ℂ) - Complex.I))
      have e₃ := (hfirst u hu).2
      rw [norm_smul, Real.norm_eq_abs] at e₃
      nlinarith [norm_nonneg ((1 : ℂ) - Complex.I)])
  obtain ⟨δ₃, K₃, W₃, hf₃, ho₃⟩ := exists_keepsLines_finger (hb := hb) (σ := σ) hP K₂.isTangle
      K₂.lower_adm K₂.upper_adm W₂
    hy hy' (hc₂ ▸ rfl) hf₂ (hprof (a * t) htε η)
    (isFingerProfile_crossing ha hκ hr hρ hk τ₀) hrη
    (fun u _ hu => ⟨by simp [hh₁, centreBump_zero hr hu], crossingTurn_of_le hr hu,
      by simp [centreBump_zero hr hu]⟩) hold hnew (by
      have h2 := deriv_deriv_lifted (a := a) (c := q.1) (ε := 0) hr
      simp only [zero_mul, add_zero] at h2
      rw [h2]
      simpa)
  -- the tangle about the old level is straight except for the finger
  have hsmall : ∀ u, |a * u ^ 2| ≤ L → |u| < r / 2 := fun u hu => by
    by_contra! hle
    have h2 : (r / 2) ^ 2 ≤ u ^ 2 := by rw [sq_le_sq, abs_of_pos (half_pos hr)]; exact hle
    rw [abs_mul, abs_of_nonneg (sq_nonneg u)] at hu
    have := hu.trans (min_le_right _ _)
    have : 0 < |a| * (r / 2) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg a)]
  classical
  set enum := (Fintype.equivFin {j // Hits (B e) δ₁ (D.gate j) c}).symm
  set τ := fun i => D.target (enum i).1
  set p := q.2 + τ₀ • Complex.I with hp
  have hwin : IsWindow ρ p τ := by
    have him : p.im = q.2.im + τ₀ := by simp [hp]
    refine ⟨hρ, fun h hh => ?_, fun i => him ▸ hfree _,
      (D.target_injective.comp Subtype.val_injective).comp enum.injective⟩
    have := W.height ⟨q.2.re, h⟩ (by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, sub_self, abs_zero, zero_add]
      rw [abs_le]; rw [him] at hh
      obtain ⟨h₁, h₂⟩ := abs_le.1 hτ₀
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩)
    exact this
  have hgated : IsGatedOn (B e) (c - D.width) (c + D.width) D.gate δ₁ := by
    rw [← hband, ← hcentre]; exact hgood.isGatedOn
  have hin : ∀ {x}, x ∈ Icc (c - L) (c + L) → x ∈ Ioo (c - D.width) (c + D.width) := fun hx =>
    ⟨by linarith [hx.1, D.width_pos], by linarith [hx.2, D.width_pos]⟩
  have hmid : c ∈ Ioo (c - D.width) (c + D.width) :=
    ⟨by linarith [D.width_pos], by linarith [D.width_pos]⟩
  have hcoords : ∀ {x j} {z : (ℝ × ℂ) × (ℝ × ℂ)} (v : ℝ × ℂ), x ∈ Icc (c - L) (c + L) →
      z.1.1 = x → D.slidCoords 1 j z v = ((x, D.target j), (0, Complex.I)) :=
    fun {x j z} v hx hz => by
      have hβ : (1 : ℝ) * D.cutoff x = 1 := by
        rw [one_mul]
        refine D.cutoff.one_of_mem_closedBall (show |x - D.centre| ≤ D.width / 2 from abs_le.2 ?_)
        constructor <;> linarith [hx.1, hx.2, hcentre]
      simp only [Slab.slidCoords, hz, hβ, slidePlace_one, slideVector_one]
  have hP' : ∀ u, |u| ≤ r / 2 → fingerCurve (fun u => q.1 + a * u ^ 2) g τf q.2 u =
      ((c + a * u ^ 2, p + (4 * turnWidth (2 * (k * u)) * ρ : ℝ) * (1 - Complex.I)),
        (0, Complex.I)) := fun u hu => by
    simp [fingerCurve, g, τf, crossingTurn_eq hr hu, centreBump_one hr hu, hp, hqc,
      Complex.real_smul]
  set M := fun x => fingerPlaces w ρ p d τ (x - c)
  have hloc : ∀ k', ∀ s ∈ times k', (δ₃ k' s).proj.1 ∈ (B e).strip (c - L) (c + L) →
      (B e).coords (δ₃ k' s) ∈ uprightPart (c - L) (c + L) M := fun k' s hs hm => by
    obtain ⟨hr', hx⟩ := (B e).mem_strip.1 hm
    by_cases hw' : InWindow k₀ s₀ η k' s
    · obtain ⟨u, hu, hst'⟩ := hw'
      have he : (B e).coords (δ₃ k' s) = fingerCurve (fun u => q.1 + a * u ^ 2) g τf q.2 u := by
        rw [K₃.isTangle.eq_of_sameTime hst']; exact hf₃ hu
      have hlev₃ : (B e).level (δ₃ k' s).proj.1 = c + a * u ^ 2 := congrArg (fun z => z.1.1) he
      rw [hlev₃] at hx
      have hu2 := hsmall u (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      rw [hP' u hu2.le] at he
      exact ⟨_, hx, _, .inr ⟨k * u, by rw [add_sub_cancel_left, hquad], rfl⟩, he⟩
    · rw [ho₃ k' s hs hw'] at hm hx ⊢
      have hmD : (δ₂ k' s).proj.1 ∈ D.region := hregion ▸
        (B e).strip_mono (by linarith [D.width_pos]) (by linarith [D.width_pos]) hm
      rcases hcases k' s hs with ⟨hn, he⟩ | ⟨j, hk', hj, he⟩
      · exact absurd (he ▸ hmD) hn
      · have hl : ((B e).coords (δ₁ k' s)).1.1 = (B e).level (δ₂ k' s).proj.1 :=
          (congrArg (fun z => z.1.1) he).symm
        have hr₁ : (δ₁ k' s).proj.1 ∈ (B e).range := (B e).strip_subset_range _ _ (hregion ▸ hk')
        have hit : Hits (B e) δ₁ (D.gate j) c := (hgated.hits_iff K₁.isTangle j (hin hx) hmid).1
          ⟨k', s, hs, hr₁, hl, hj⟩
        rw [he, hcoords _ hx hl]
        exact ⟨_, hx, _, .inl ⟨enum.symm ⟨j, hit⟩, by simp [τ]⟩, rfl⟩
  set α := StatedTangle.ofStrands δ₃ K₃.isTangle σ
  have hα : α.strands = δ₃ := StatedTangle.strands_ofStrands _ _ _
  have hsupp : {z ∈ α.support | z.proj.1 ∈ (B e).strip (c - L) (c + L)} =
      (B e).point '' uprightPart (c - L) (c + L) M := by
    ext z
    constructor
    · rintro ⟨hz, hm⟩
      obtain ⟨k', s, hs, rfl⟩ := (mem_support_ofStrands _).1 hz
      exact ⟨_, hloc k' s hs hm, (B e).point_coords ((B e).strip_subset_range _ _ hm)⟩
    · rintro ⟨_, ⟨x, hx, P, hPM, rfl⟩, rfl⟩
      refine ⟨?_, (B e).mem_strip.2 ⟨⟨_, rfl⟩, by
        rwa [(B e).proj_point, LevelBand.thick, (B e).level_toFun]⟩⟩
      refine (mem_support_ofStrands _).2 ?_
      rcases hPM with ⟨i, rfl⟩ | ⟨u, hux, rfl⟩
      · obtain ⟨k', s, hs, hr₁, hl, hj⟩ :=
          (hgated.hits_iff K₁.isTangle _ (hin hx) hmid).2 (enum i).2
        have hreg : (δ₁ k' s).proj.1 ∈ D.region := hregion ▸ (B e).mem_strip.2
          ⟨hr₁, by rw [hl]; exact Ioo_subset_Icc_self (hin hx)⟩
        refine ⟨k', s, hs, ?_⟩
        rw [ho₃ k' s hs fun hw' => hoff hw' hreg]
        rcases hcases k' s hs with ⟨hn, -⟩ | ⟨j, -, hj', he⟩
        · exact absurd hreg hn
        · obtain rfl := D.gate_unique hj' hj
          rw [hcoords _ hx hl] at he
          have hr₂ : (δ₂ k' s).proj.1 ∈ (B e).range :=
            hband ▸ (slidStrands_level hgood hs).1.2 (hband.symm ▸ hr₁)
          exact (((B e).point_coords hr₂).symm.trans (congrArg (B e).point he))
      · obtain ⟨u, rfl⟩ : ∃ u', u = k * u' := ⟨u / k, by field_simp⟩
        rw [hquad] at hux
        have hu2 := hsmall u (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        have hu : u ∈ Ioo (-η) η := by
          rw [abs_lt] at hu2; constructor <;> linarith [hu2.1, hu2.2]
        refine ⟨k₀, s₀ + u, htime u (Ioo_subset_Icc_self hu), ?_⟩
        have he : (B e).coords (δ₃ k₀ (s₀ + u)) = _ := (hf₃ hu).trans (hP' u hu2.le)
        rw [← (B e).point_coords (W₃.mem u (Ioo_subset_Icc_self hu)).2, he,
          show x = c + a * u ^ 2 by linarith]
  -- the values
  have hc₃ : critTimes (B e) y y' δ₃ = {(k₀, s₀)} := K₃.crit.trans hc₂
  have hapex : strandLevel (B e) (δ₃ k₀) s₀ = c := by
    simpa [windowCurve, fingerCurve, strandLevel, hqc] using congrArg (fun z => z.1.1) (hf₃ h0)
  have htr₃ : ∀ z ∈ Icc y y', z ≠ c → IsTransverseAt (B e) z δ₃ := fun z hz hne =>
    K₃.isTangle.isTransverseAt_of_critTimes hz fun z' hz' he => hne (by
      rw [hc₃] at hz'
      obtain rfl : z' = (k₀, s₀) := hz'
      exact he.symm.trans hapex)
  have hz₁ : c - w / 2 ∈ Icc y y' := ⟨by linarith, by linarith⟩
  have hz₂ : c + w / 2 ∈ Icc y y' := ⟨by linarith, by linarith⟩
  have hadm : ∀ z ∈ Icc (c - L) (c + L), z ∈ Icc y y' → z ≠ c →
      IsAdmissible B (lineLevels e z) α.strands := fun z hzL hz hne => hα ▸
    isAdmissible_lineLevels.2 ⟨(isAdmissible_lineLevels.1 K₃.lower_adm).1,
      isAdmissibleAt_finger K₃.isTangle hzL (htr₃ z hz hne) hwin hloc⟩
  have hA₁ := hadm (c - w / 2) ⟨by linarith, by linarith⟩ hz₁ (by intro h; linarith)
  have hA₂'' := hadm (c + w / 2) ⟨by linarith, by linarith⟩ hz₂ (by intro h; linarith)
  have hmiddle : lineValue hb v e (c - w / 2) K₃.isTangle σ =
      lineValue hb v e (c + w / 2) K₃.isTangle σ := by
    rcases Int.units_eq_one_or d with h | h
    · have := hfinger α c L w ρ p d _ τ hw (min_le_left _ _) hwin
        (by simpa [h, lineLevels] using hA₁) (by simpa [h, lineLevels] using hA₂'') hsupp
      simpa [h, lineValue, lineLevels] using this
    · have := hfinger α c L w ρ p d _ τ hw (min_le_left _ _) hwin
        (by simpa [h, lineLevels, ← sub_neg_eq_add, neg_div] using hA₂'')
        (by simpa [h, lineLevels, ← sub_eq_add_neg, neg_div] using hA₁) hsupp
      simpa [h, lineValue, lineLevels, ← sub_eq_add_neg, neg_div] using this.symm
  have hlow : lineValue hb v e y K₃.isTangle σ = lineValue hb v e (c - w / 2) K₃.isTangle σ :=
    levelValue_eq_of_isTransverseAt hP hS (by linarith) (hα.symm ▸ K₃.lower_adm) hA₁
      fun z hz => hα.symm ▸ htr₃ z ⟨hz.1, by linarith [hz.2]⟩ (by intro h; linarith [hz.2])
  have hhigh : lineValue hb v e (c + w / 2) K₃.isTangle σ = lineValue hb v e y' K₃.isTangle σ :=
    levelValue_eq_of_isTransverseAt hP hS (by linarith) hA₂'' (hα.symm ▸ K₃.upper_adm)
      fun z hz => hα.symm ▸ htr₃ z ⟨by linarith [hz.1], hz.2⟩ (by intro h; linarith [hz.1])
  exact (K₁.lower_value.trans K₂.lower_value).trans <| K₃.lower_value.trans <| hlow.trans <|
      hmiddle.trans <|
    hhigh.trans <| K₃.upper_value.symm.trans (K₂.upper_value.symm.trans K₁.upper_value.symm)

end Canon.Skein
