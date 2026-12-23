import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.CriticalLevels.Standard

/-!
# Moves of upright fingers

In a window in which a strand is an upright finger the profile may be changed near the centre
without changing values at the lines outside the ball. So the apex of a standard critical point may
be raised or lowered a little.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {γ : Strands F n m} {b : LevelBand F}
  {k₀ : Fin n ⊕ Fin m} {s₀ η R r a κ : ℝ} {q : ℝ × ℂ} {h g τ h' g' τ' : ℝ → ℝ} {P : ℂ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Profiles that differ only near the centre and stay in the ball give window data. -/
lemma isWindowData_finger (hf : EqOn (windowCurve b γ k₀ s₀) (fingerCurve h g τ P) (Ioo (-η) η))
    (H : IsFingerProfile η a κ h g τ) (H' : IsFingerProfile η a κ h' g' τ') (hrη : r < η)
    (hagree : ∀ u ∈ Ioo (-η) η, r ≤ |u| → h' u = h u ∧ g' u = g u ∧ τ' u = τ u)
    (hold : ∀ u, |u| < r → dist (fingerCurve h g τ P u).1 q ≤ R)
    (hnew : ∀ u, |u| < r → dist (fingerCurve h' g' τ' P u).1 q ≤ R) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) :
    IsWindowData b γ k₀ s₀ η r q R
      fun u => (1 - l) • windowCurve b γ k₀ s₀ u + l • fingerCurve h' g' τ' P u := by
  set f := fun u => (1 - l) • windowCurve b γ k₀ s₀ u + l • fingerCurve h' g' τ' P u
  set hm := fun u => (1 - l) * h u + l * h' u
  set gm := fun u => (1 - l) * g u + l * g' u
  set τm := fun u => (1 - l) * τ u + l * τ' u
  have hM := H.mix H' hl
  have he : EqOn f (fingerCurve hm gm τm P) (Ioo (-η) η) := fun u hu => by
    show (1 - l) • windowCurve b γ k₀ s₀ u + l • fingerCurve h' g' τ' P u = _
    rw [hf hu, IsFingerProfile.mix_curve]
  have hev : ∀ u ∈ Ioo (-η) η, f =ᶠ[𝓝 u] fingerCurve hm gm τm P := fun u hu =>
    (isOpen_Ioo.eventually_mem hu).mono he
  have hmem : ∀ {u}, |u| < r → u ∈ Ioo (-η) η := fun hu => by
    rw [abs_lt] at hu; constructor <;> linarith [hu.1, hu.2]
  refine ⟨hrη, fun u hu => hM.contDiff_curve.contDiffAt.congr_of_eventuallyEq (hev u hu),
    fun u hu hru => ?_, fun u hu => hf (hmem hu) ▸ hold u hu, fun u hu => ?_, ?_, fun u hu => ?_⟩
  · obtain ⟨e₁, e₂, e₃⟩ := hagree u hu hru
    rw [he hu, hf hu]
    simp only [hm, gm, τm, fingerCurve, e₁, e₂, e₃, ← add_mul, sub_add_cancel, one_mul]
  · refine (convex_closedBall q R).segment_subset (x := (windowCurve b γ k₀ s₀ u).1)
      (y := (fingerCurve h' g' τ' P u).1) (hf (hmem hu) ▸ hold u hu) (hnew u hu) ?_
    exact ⟨1 - l, l, sub_nonneg.2 hl.2, hl.1, by ring, rfl⟩
  · exact hM.injOn_curve.congr fun u hu => congrArg Prod.fst (he hu).symm
  · rw [EventuallyEq.deriv_eq ((hev u hu).mono fun x hx => congrArg Prod.fst hx), he hu]
    exact hM.independent_curve hu

variable {ι : Type*} [Finite ι] [DecidableEq ι] {B : ι → LevelBand F} {V : Type*}
  {hb : Pairwise (Disjoint on fun e => (B e).range)} {v : StatedTangle F → V} {e : ι} {y y' : ℝ}
  {σ : Fin m × Bool → ℤˣ}

/-- **Moves of fingers keep the lines.** -/
theorem exists_keepsLines_finger (hP : IsStepInvariant B v) (hT : IsTangle γ)
    (hA : IsAdmissible B (lineLevels e y) γ) (hA' : IsAdmissible B (lineLevels e y') γ)
    (W : IsWindowAt (B e) γ k₀ s₀ η q R) (hy : y < q.1 - R) (hy' : q.1 + R < y')
    (hz : (k₀, s₀) ∈ critTimes (B e) y y' γ)
    (hf : EqOn (windowCurve (B e) γ k₀ s₀) (fingerCurve h g τ P) (Ioo (-η) η))
    (H : IsFingerProfile η a κ h g τ) (H' : IsFingerProfile η a κ h' g' τ') (hrη : r < η)
    (hagree : ∀ u ∈ Ioo (-η) η, r ≤ |u| → h' u = h u ∧ g' u = g u ∧ τ' u = τ u)
    (hold : ∀ u, |u| < r → dist (fingerCurve h g τ P u).1 q ≤ R)
    (hnew : ∀ u, |u| < r → dist (fingerCurve h' g' τ' P u).1 q ≤ R)
    (h2 : deriv (deriv h') 0 ≠ 0) :
    ∃ δ, KeepsLines hb v e y y' σ hT δ ∧ IsWindowAt (B e) δ k₀ s₀ η q R ∧
      EqOn (windowCurve (B e) δ k₀ s₀) (fingerCurve h' g' τ' P) (Ioo (-η) η) ∧
      ∀ k, ∀ s ∈ times k, ¬InWindow k₀ s₀ η k s → δ k s = γ k s := by
  have hne : ∀ {h g τ : ℝ → ℝ}, IsFingerProfile η a κ h g τ → ∀ u ∈ Ioo (-η) η, u ≠ 0 →
      deriv (fun x => (fingerCurve h g τ P x).1.1) u ≠ 0 := fun {h g τ} H u hu hu0 hd => by
    simpa [show deriv h u = 0 from hd] using H.slope u hu hu0
  have hzero : ∀ u ∈ Ioo (-η) η, u ≠ 0 →
      deriv (fun x => (windowCurve (B e) γ k₀ s₀ x).1.1) u ≠ 0 := fun u hu hu0 => by
    rw [EventuallyEq.deriv_eq ((isOpen_Ioo.eventually_mem hu).mono fun x hx =>
      congrArg (fun p => p.1.1) (hf hx))]
    exact hne H u hu hu0
  obtain ⟨Hd, hK⟩ := keepsLines_windowStrands (hb := hb) (σ := σ) hP hT hA hA' W hy hy'
    (fun l hl => isWindowData_finger hf H H' hrη hagree hold hnew hl) hz hzero (hne H')
    H'.slope_zero fun _ => h2
  exact ⟨_, hK, Hd.isWindowAt W hT, fun u hu => Hd.coords_eq W hT hu,
    fun k s hs hw => Hd.eq_self W hT hs hw⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The second derivative of a parabola with a constant added near zero. -/
lemma deriv_deriv_lifted {a c ε r : ℝ} (hr : 0 < r) :
    deriv (deriv fun u => c + a * u ^ 2 + ε * centreBump r u) 0 = 2 * a := by
  have hev : (fun u => c + a * u ^ 2 + ε * centreBump r u) =ᶠ[𝓝 0]
      fun u => c + ε + a * u ^ 2 := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).eventually_mem
      (show |(0 : ℝ)| < r / 2 by simpa using half_pos hr)] with u hu
    rw [centreBump_one hr (le_of_lt hu)]
    ring
  rw [hev.deriv.deriv_eq]
  simp
  ring

/-- A small multiple of the bump keeps the profile of a parabola. -/
lemma exists_lift_profile {a κ r c : ℝ} (ha : a ≠ 0) (hκ : κ ≠ 0) (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| ≤ ε₀ → ∀ η, IsFingerProfile η a κ
      (fun u => c + a * u ^ 2 + ε * centreBump r u) (fun u => κ * u) 0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    ((contDiff_infty_iff_deriv.1 (contDiff_centreBump r)).2.continuous.continuousOn)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨by linarith, hr.le⟩)
  refine ⟨|a| * r / (2 * (C + 1)), by positivity, fun ε hε η => ?_⟩
  have hd : ∀ u, HasDerivAt (fun u => c + a * u ^ 2 + ε * centreBump r u)
      (a * (2 * u) + ε * deriv (centreBump r) u) u := fun u =>
    ((((hasDerivAt_id' u).fun_pow 2).const_mul a).const_add c |>.congr_deriv (by simp)).add
      (((contDiff_centreBump r).differentiable (by simp) u).hasDerivAt.const_mul ε)
  have hbound : ∀ u : ℝ, u ≠ 0 → |ε * deriv (centreBump r) u| < |a| * |u| := fun u hu => by
    have hpos : 0 < |a| * |u| := by positivity
    rcases lt_or_ge |u| (r / 2) with h | h
    · have he : centreBump r =ᶠ[𝓝 u] fun _ => 1 :=
        ((isOpen_lt continuous_abs continuous_const).eventually_mem h).mono fun x hx =>
          centreBump_one hr (le_of_lt hx)
      rw [he.deriv_eq]
      simpa using hpos
    rcases le_or_gt |u| r with h' | h'
    · rw [abs_mul]
      calc |ε| * |deriv (centreBump r) u| ≤ |a| * r / (2 * (C + 1)) * C :=
            mul_le_mul hε (hC u (abs_le.1 h')) (abs_nonneg _) (by positivity)
        _ < |a| * r / (2 * (C + 1)) * (C + 1) := by
            have : 0 < |a| * r / (2 * (C + 1)) := by positivity
            nlinarith
        _ = |a| * (r / 2) := by field_simp
        _ ≤ |a| * |u| := mul_le_mul_of_nonneg_left h (abs_nonneg a)
    · have he : centreBump r =ᶠ[𝓝 u] fun _ => 0 :=
        ((isOpen_lt continuous_const continuous_abs).eventually_mem h').mono fun x hx =>
          centreBump_zero hr (le_of_lt hx)
      rw [he.deriv_eq]
      simpa using hpos
  refine ⟨(contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).add
    (contDiff_const.mul (contDiff_centreBump r)), contDiff_const.mul contDiff_id, contDiff_const,
    fun u _ hu => ?_, ?_, fun u _ hu => ?_, mul_zero κ, ?_⟩
  · rw [(hd u).deriv]
    have h₁ := mul_lt_mul_of_pos_left (hbound u hu) (show 0 < |a| * |u| by positivity)
    have h₂ : -(|a| * |u| * |ε * deriv (centreBump r) u|) ≤
        a * u * (ε * deriv (centreBump r) u) := by
      rw [← abs_mul, ← abs_mul]
      exact neg_abs_le _
    nlinarith [sq_abs a, sq_abs u]
  · rw [(hd 0).deriv]
    have he : centreBump r =ᶠ[𝓝 0] fun _ => 1 :=
      ((isOpen_lt continuous_abs continuous_const).eventually_mem
        (show |(0 : ℝ)| < r / 2 by simpa using half_pos hr)).mono fun x hx =>
          centreBump_one hr (le_of_lt hx)
    simp [he.deriv_eq]
  · rw [show κ * u * (κ * u) = (κ * u) ^ 2 by ring]
    positivity
  · rw [((hasDerivAt_id' (0 : ℝ)).const_mul κ).deriv]
    simpa using mul_self_pos.2 hκ

/-- A standard critical point has small windows in which it is the parabola throughout. -/
theorem IsStandardAt.exists_window (hst : IsStandardAt b γ k₀ s₀ a κ) (hT : IsTangle γ)
    (hs : s₀ ∈ times k₀) (hr : (γ k₀ s₀).proj.1 ∈ b.range) {ε : ℝ} (hε : 0 < ε) :
    ∃ η R, R ≤ ε ∧ IsWindowAt b γ k₀ s₀ η (b.coords (γ k₀ s₀)).1 R ∧
      EqOn (windowCurve b γ k₀ s₀) (standardCurve (b.coords (γ k₀ s₀)).1 a κ) (Ioo (-η) η) := by
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.1 hst
  obtain ⟨η, R, hη, hR, W⟩ := exists_isWindowAt (b := b) hT
    (hT.mem_innerTimes hs (b.isInteriorPoint hr)) hr hr0 hε
  refine ⟨η, R, hR, W, fun u hu => ?_⟩
  rw [hball (y := u) (by
    rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hu.1, hu.2])]
  simp [windowCurve]

/-- **Raising and lowering**: the apex of a standard critical point moves by any small amount,
keeping the lines and the levels of the other critical times. -/
theorem exists_critical_lift (hP : IsStepInvariant B v) (hT : IsTangle γ)
    (hA : IsAdmissible B (lineLevels e y) γ) (hA' : IsAdmissible B (lineLevels e y') γ)
    (hz : (k₀, s₀) ∈ critTimes (B e) y y' γ) (ha : a ≠ 0) (hκ : κ ≠ 0)
    (hst : IsStandardAt (B e) γ k₀ s₀ a κ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| ≤ ε₀ → ∃ δ, KeepsLines hb v e y y' σ hT δ ∧
      IsStandardAt (B e) δ k₀ s₀ a κ ∧
      strandLevel (B e) (δ k₀) s₀ = strandLevel (B e) (γ k₀) s₀ + ε ∧
      ∀ z ∈ critTimes (B e) y y' γ, z ≠ (k₀, s₀) →
        strandLevel (B e) (δ z.1) z.2 = strandLevel (B e) (γ z.1) z.2 := by
  have hlev : strandLevel (B e) (γ k₀) s₀ ∈ Ioo y y' := strandLevel_mem_Ioo hT hA hA' hz
  set c := strandLevel (B e) (γ k₀) s₀
  obtain ⟨η, R, hR, W, hf⟩ := hst.exists_window hT
    (Icc_subset_times k₀ (Ico_subset_Icc_self hz.1)) ((B e).strip_subset_range _ _ hz.2.1)
    (half_pos (lt_min (sub_pos.2 hlev.1) (sub_pos.2 hlev.2)))
  set q := ((B e).coords (γ k₀ s₀)).1 with hq
  have hqc : q.1 = c := rfl
  have hy : y < q.1 - R := by linarith [min_le_left (c - y) (y' - c), hlev.1]
  have hy' : q.1 + R < y' := by linarith [min_le_right (c - y) (y' - c), hlev.2]
  obtain ⟨r, ⟨hr, hrη⟩, hball⟩ : ∃ r ∈ Ioo (0 : ℝ) η, ∀ u, |u| < r →
      dist (standardCurve q a κ u).1 q ≤ R / 2 := by
    have hc : ContinuousAt (fun u => (standardCurve q a κ u).1) 0 :=
      (isFingerProfile_standard q ha hκ η).contDiff_curve.continuous.continuousAt.fst
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 ((hc.dist continuousAt_const).eventually
      (gt_mem_nhds (show dist (standardCurve q a κ 0).1 q < R / 2 by
        simpa [standardCurve_zero] using half_pos W.radius_pos)))
    refine ⟨min r (η / 2), ⟨lt_min hr (half_pos W.pos),
      (min_le_right _ _).trans_lt (half_lt_self W.pos)⟩, fun u hu => ?_⟩
    exact (h (y := u) (by rw [Real.dist_eq, sub_zero]; exact hu.trans_le (min_le_left _ _))).le
  obtain ⟨ε₀, hε₀, hprof⟩ := exists_lift_profile (c := q.1) ha hκ hr
  refine ⟨min ε₀ (R / 2), lt_min hε₀ (half_pos W.radius_pos), fun ε hε => ?_⟩
  obtain ⟨δ, K, -, hfδ, ho⟩ := exists_keepsLines_finger (hb := hb) (σ := σ) hP hT hA hA' W hy hy'
    hz hf (isFingerProfile_standard q ha hκ η) (hprof ε (hε.trans (min_le_left _ _)) η) hrη
    (fun u _ hu => ⟨by simp [centreBump_zero hr hu], rfl, rfl⟩)
    (fun u hu => (hball u hu).trans (half_le_self W.radius_pos.le))
    (fun u hu => by
      have h₁ : dist (fingerCurve (fun u => q.1 + a * u ^ 2 + ε * centreBump r u) (fun u => κ * u) 0
          q.2 u).1 (standardCurve q a κ u).1 ≤ R / 2 := by
        simp only [standardCurve, fingerCurve, Prod.dist_eq, dist_self, Real.dist_eq]
        refine max_le ?_ (by positivity [W.radius_pos])
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (centreBump_mem r u).1]
        exact (mul_le_of_le_one_right (abs_nonneg ε) (centreBump_mem r u).2).trans
          (hε.trans (min_le_right _ _))
      linarith [dist_triangle (fingerCurve (fun u => q.1 + a * u ^ 2 + ε * centreBump r u)
        (fun u => κ * u) 0 q.2 u).1 (standardCurve q a κ u).1 q, hball u hu])
    (by rw [deriv_deriv_lifted hr]; simpa using ha)
  have h0 : (0 : ℝ) ∈ Ioo (-η) η := ⟨neg_lt_zero.2 W.pos, W.pos⟩
  have hc₀ : (windowCurve (B e) δ k₀ s₀ 0).1 = (q.1 + ε, q.2) := by
    rw [hfδ h0]
    simp [fingerCurve, centreBump_one hr (show |(0 : ℝ)| ≤ r / 2 by simpa using (half_pos hr).le)]
  refine ⟨δ, K, ?_, ?_, fun z hz' hne => strandLevel_eq_of_window hT ho hz.1 (fun u hu hu0 => ?_)
    hz' hne⟩
  · rw [IsStandardAt, hc₀]
    filter_upwards [isOpen_Ioo.eventually_mem h0,
      (isOpen_lt continuous_abs continuous_const).eventually_mem
        (show |(0 : ℝ)| < r / 2 by simpa using half_pos hr)] with u hu hu'
    rw [hfδ hu]
    simp [standardCurve, fingerCurve, centreBump_one hr (le_of_lt hu')]
    ring
  · have := congrArg Prod.fst hc₀
    simpa [windowCurve, strandLevel, hqc] using this
  · rw [EventuallyEq.deriv_eq ((isOpen_Ioo.eventually_mem hu).mono fun x hx =>
      congrArg (fun p => p.1.1) (hf hx))]
    intro hd
    have hS := (isFingerProfile_standard q ha hκ η).slope u hu hu0
    rw [show deriv (fun u => q.1 + a * u ^ 2) u = 0 from hd] at hS
    simp at hS

end Canon.Skein
