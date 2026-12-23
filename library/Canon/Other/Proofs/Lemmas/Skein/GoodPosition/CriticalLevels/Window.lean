import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.CriticalLevels.Crit

/-!
# Windows around a time of a strand

A window around a time of a strand over a band is an interval of times with a ball of coordinates
that no other point of the tangle enters. The coordinates in a window may be changed inside the
ball.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {γ : Strands F n m} {b : LevelBand F}
  {k₀ k : Fin n ⊕ Fin m} {s₀ s η η' R : ℝ} {q : ℝ × ℂ} {f : ℝ → (ℝ × ℂ) × (ℝ × ℂ)}

/-- The time is, up to the period, less than `η` away from `s₀`. -/
def InWindow (k₀ : Fin n ⊕ Fin m) (s₀ η : ℝ) (k : Fin n ⊕ Fin m) (s : ℝ) : Prop :=
  ∃ u ∈ Ioo (-η) η, SameTime k₀ (s₀ + u) k s

/-- The times less than `η` from `s₀` are inner times over the band, and only they have their
coordinates in the ball of radius `R` about `q`, which has its heights in the unit interval. -/
structure IsWindowAt (b : LevelBand F) (γ : Strands F n m) (k₀ : Fin n ⊕ Fin m) (s₀ η : ℝ)
    (q : ℝ × ℂ) (R : ℝ) : Prop where
  pos : 0 < η
  lt_half : η < 1 / 2
  radius_pos : 0 < R
  mem : ∀ u ∈ Icc (-η) η, s₀ + u ∈ innerTimes k₀ ∧ (γ k₀ (s₀ + u)).proj.1 ∈ b.range
  height : ∀ P : ℂ, dist P q.2 ≤ R → P.im ∈ Ioo (0 : ℝ) 1
  separated : ∀ k, ∀ s ∈ times k, (γ k s).proj.1 ∈ b.range →
    dist (b.coords (γ k s)).1 q ≤ R → InWindow k₀ s₀ η k s

/-- The coordinates of a strand as a function of the time from `s₀`. -/
def windowCurve (b : LevelBand F) (γ : Strands F n m) (k₀ : Fin n ⊕ Fin m) (s₀ u : ℝ) :
    (ℝ × ℂ) × (ℝ × ℂ) :=
  b.coords (γ k₀ (s₀ + u))

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A time has one place in a short window. -/
lemma eq_of_sameTime_window (hη : η ≤ 1 / 2) {u u' : ℝ} (hu : u ∈ Ioo (-η) η)
    (hu' : u' ∈ Ioo (-η) η) (h : SameTime k₀ (s₀ + u) k s) (h' : SameTime k₀ (s₀ + u') k s) :
    u = u' := by
  obtain ⟨-, j, hj, -⟩ := h
  obtain ⟨-, j', hj', -⟩ := h'
  have he : u - u' = ((j' - j : ℤ) : ℝ) := by push_cast; linarith
  have : j' - j = 0 := by
    have h1 : (((j' - j : ℤ) : ℝ)) < ((1 : ℤ) : ℝ) := by push_cast at he ⊢; linarith [hu.2, hu'.1]
    have h2 : ((-1 : ℤ) : ℝ) < (((j' - j : ℤ) : ℝ)) := by push_cast at he ⊢; linarith [hu.1, hu'.2]
    have h1' := Int.cast_lt.1 h1
    have h2' := Int.cast_lt.1 h2
    omega
  rw [this] at he
  simpa [sub_eq_zero] using he

open scoped Classical in
/-- The coordinates `f` in the window and those of the strands elsewhere. -/
def windowCoords (b : LevelBand F) (γ : Strands F n m) (k₀ : Fin n ⊕ Fin m) (s₀ η : ℝ)
    (f : ℝ → (ℝ × ℂ) × (ℝ × ℂ)) : Fin n ⊕ Fin m → ℝ → (ℝ × ℂ) × (ℝ × ℂ) :=
  fun k s => if h : InWindow k₀ s₀ η k s then f h.choose else b.coords (γ k s)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- In the window the coordinates are those of `f`. -/
lemma windowCoords_of_sameTime (hη : η ≤ 1 / 2) {u : ℝ} (hu : u ∈ Ioo (-η) η)
    (h : SameTime k₀ (s₀ + u) k s) : windowCoords b γ k₀ s₀ η f k s = f u := by
  have hw : InWindow k₀ s₀ η k s := ⟨u, hu, h⟩
  rw [windowCoords, dif_pos hw,
    eq_of_sameTime_window hη hw.choose_spec.1 hu hw.choose_spec.2 h]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Outside the window the coordinates stay. -/
lemma windowCoords_of_not (h : ¬InWindow k₀ s₀ η k s) :
    windowCoords b γ k₀ s₀ η f k s = b.coords (γ k s) :=
  dif_neg h

/-- The mixture of window coordinates is the mixture in the window. -/
lemma mixCoords_windowCoords (hT : IsTangle γ) (l : ℝ) :
    mixCoords b γ (windowCoords b γ k₀ s₀ η f) l =
      windowCoords b γ k₀ s₀ η fun u => (1 - l) • windowCurve b γ k₀ s₀ u + l • f u := by
  funext k s
  by_cases h : InWindow k₀ s₀ η k s
  · simp only [mixCoords, windowCoords, dif_pos h, windowCurve,
      ← hT.eq_of_sameTime h.choose_spec.2]
  · simp only [mixCoords, windowCoords, dif_neg h]
    module

/-- New coordinates for a window: equal to the old ones from `η'` on, inside the ball before, and
not meeting, framed transversally. -/
structure IsWindowData (b : LevelBand F) (γ : Strands F n m) (k₀ : Fin n ⊕ Fin m) (s₀ η η' : ℝ)
    (q : ℝ × ℂ) (R : ℝ) (f : ℝ → (ℝ × ℂ) × (ℝ × ℂ)) : Prop where
  lt_outer : η' < η
  contDiffAt : ∀ u ∈ Ioo (-η) η, ContDiffAt ℝ ∞ f u
  agree : ∀ u ∈ Ioo (-η) η, η' ≤ |u| → f u = windowCurve b γ k₀ s₀ u
  old_mem : ∀ u, |u| < η' → dist (windowCurve b γ k₀ s₀ u).1 q ≤ R
  new_mem : ∀ u, |u| < η' → dist (f u).1 q ≤ R
  injective : InjOn (fun u => (f u).1) (Ioo (-η) η)
  independent : ∀ u ∈ Ioo (-η) η, LinearIndependent ℝ ![deriv (fun x => (f x).1) u, (f u).2]

/-- The strands changed in a window. -/
def windowStrands (b : LevelBand F) (γ : Strands F n m) (k₀ : Fin n ⊕ Fin m) (s₀ η : ℝ) (q : ℝ × ℂ)
    (R : ℝ) (f : ℝ → (ℝ × ℂ) × (ℝ × ℂ)) : Strands F n m :=
  stripStrands b (q.1 - R) (q.1 + R) (windowCoords b γ k₀ s₀ η f) γ

/-- A point of the ball lies in its interval of levels. -/
lemma level_mem_of_dist_le {p : ℝ × ℂ} (h : dist p q ≤ R) :
    p.1 ∈ Icc (q.1 - R) (q.1 + R) ∧ dist p.2 q.2 ≤ R := by
  have h₁ : dist p.1 q.1 ≤ R := (le_max_left _ _).trans h
  rw [Real.dist_eq, abs_le] at h₁
  exact ⟨⟨by linarith, by linarith⟩, (le_max_right _ _).trans h⟩

variable (W : IsWindowAt b γ k₀ s₀ η q R) (hT : IsTangle γ)
include W hT

/-- A time of the window is a time over the band. -/
lemma IsWindowAt.mem_of_inWindow (h : InWindow k₀ s₀ η k s) :
    s ∈ innerTimes k ∧ (γ k s).proj.1 ∈ b.range := by
  obtain ⟨u, hu, hst⟩ := h
  obtain ⟨hi, hr⟩ := W.mem u (Ioo_subset_Icc_self hu)
  rw [hT.eq_of_sameTime hst]
  refine ⟨?_, hr⟩
  obtain ⟨rfl, j, rfl, hj⟩ := hst
  rcases k₀ with i | i
  · trivial
  · simpa [hj rfl] using hi

variable (Hd : IsWindowData b γ k₀ s₀ η η' q R f)
include Hd

namespace IsWindowData

/-- Away from the inner window the coordinates stay. -/
lemma windowCoords_eq (h : ∀ u ∈ Ioo (-η) η, SameTime k₀ (s₀ + u) k s → η' ≤ |u|) :
    windowCoords b γ k₀ s₀ η f k s = b.coords (γ k s) := by
  by_cases hw : InWindow k₀ s₀ η k s
  · obtain ⟨u, hu, hst⟩ := hw
    rw [windowCoords_of_sameTime W.lt_half.le hu hst, Hd.agree u hu (h u hu hst), windowCurve,
      ← hT.eq_of_sameTime hst]
  · exact windowCoords_of_not hw

/-- A point that moves starts and ends in the ball. -/
lemma mem_ball (h : windowCoords b γ k₀ s₀ η f k s ≠ b.coords (γ k s)) :
    (γ k s).proj.1 ∈ b.range ∧ dist (b.coords (γ k s)).1 q ≤ R ∧
      dist (windowCoords b γ k₀ s₀ η f k s).1 q ≤ R := by
  obtain ⟨u, hu, hst, hu'⟩ : ∃ u ∈ Ioo (-η) η, SameTime k₀ (s₀ + u) k s ∧ |u| < η' := by
    by_contra hne
    push Not at hne
    exact h (Hd.windowCoords_eq W hT hne)
  refine ⟨(W.mem_of_inWindow hT ⟨u, hu, hst⟩).2, ?_, ?_⟩
  · rw [hT.eq_of_sameTime hst]
    exact Hd.old_mem u hu'
  · rw [windowCoords_of_sameTime W.lt_half.le hu hst]
    exact Hd.new_mem u hu'

/-- Near a time outside the window the coordinates stay. -/
lemma eventually_windowCoords_eq (h : ¬InWindow k₀ s₀ η k s) :
    ∀ᶠ x in 𝓝 s, windowCoords b γ k₀ s₀ η f k x = b.coords (γ k x) := by
  filter_upwards [Metric.ball_mem_nhds s (sub_pos.2 Hd.lt_outer)] with x hx
  refine Hd.windowCoords_eq W hT fun u hu hst => le_of_not_gt fun hlt => h ?_
  obtain ⟨rfl, j, rfl, hj⟩ := hst
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hx
  rw [abs_lt] at hlt
  exact ⟨s - s₀ - j, ⟨by linarith, by linarith⟩, rfl, j, by ring, hj⟩

/-- **Window coordinates may be put on the strands.** -/
theorem isStripData : IsStripData b (q.1 - R) (q.1 + R) γ (windowCoords b γ k₀ s₀ η f) := by
  refine ⟨fun k s hs hr => ?_, fun k s hs hr hm => ?_, fun i s => ?_, fun k s hs hm => ?_,
    fun k s hs hm => ?_, fun k k' s hs s' hs' hm hm' e => ?_, fun k s hs hm => ?_⟩
  · by_cases hw : InWindow k₀ s₀ η k s
    · obtain ⟨u, hu, rfl, j, rfl, hj⟩ := hw
      have he : s₀ + u + j - (s₀ + j) = u := by ring
      have hsh : ContDiffAt ℝ ∞ (fun x : ℝ => f (x - (s₀ + j))) (s₀ + u + j) :=
        ContDiffAt.comp (g := f) (f := fun x : ℝ => x - (s₀ + j)) (s₀ + u + j)
          (by rw [he]; exact Hd.contDiffAt u hu) (contDiffAt_id.sub contDiffAt_const)
      refine hsh.congr_of_eventuallyEq ?_
      filter_upwards [(show ContinuousAt (fun x : ℝ => x - (s₀ + j)) (s₀ + u + j) by
        fun_prop).preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa [add_assoc] using hu))]
        with x hx
      exact windowCoords_of_sameTime W.lt_half.le hx ⟨rfl, j, by ring, hj⟩
    · exact (hT.contDiffAt_coords (innerTimes_subset_times k hs) hr).congr_of_eventuallyEq
        (Hd.eventually_windowCoords_eq W hT hw)
  · by_contra hne
    obtain ⟨-, hd, -⟩ := Hd.mem_ball W hT hne
    exact hm (b.mem_strip.2 ⟨hr, (level_mem_of_dist_le hd).1⟩)
  · by_cases hw : InWindow k₀ s₀ η (.inl i) s
    · obtain ⟨u, hu, hst⟩ := hw
      have hst' : SameTime k₀ (s₀ + u) (.inl i) (s + 1) :=
        hst.trans ⟨rfl, 1, by push_cast; ring, fun h => by simp at h⟩
      rw [windowCoords_of_sameTime W.lt_half.le hu hst,
        windowCoords_of_sameTime W.lt_half.le hu hst']
    · have hw' : ¬InWindow k₀ s₀ η (.inl i) (s + 1) := fun ⟨u, hu, hst⟩ => hw
        ⟨u, hu, hst.trans ⟨rfl, -1, by push_cast; ring, fun h => by simp at h⟩⟩
      rw [windowCoords_of_not hw, windowCoords_of_not hw',
        show γ (.inl i) (s + 1) = γ (.inl i) s from hT.loops.periodic i s]
  · by_cases he : windowCoords b γ k₀ s₀ η f k s = b.coords (γ k s)
    · rw [he]; exact (b.mem_strip.1 hm).2
    · exact (level_mem_of_dist_le (Hd.mem_ball W hT he).2.2).1
  · by_cases he : windowCoords b γ k₀ s₀ η f k s = b.coords (γ k s)
    · rw [he]; exact hT.height_mem hs
    · exact W.height _ (level_mem_of_dist_le (Hd.mem_ball W hT he).2.2).2
  · by_cases hw : InWindow k₀ s₀ η k s ∧ InWindow k₀ s₀ η k' s'
    · obtain ⟨⟨u, hu, hst⟩, ⟨u', hu', hst'⟩⟩ := hw
      rw [windowCoords_of_sameTime W.lt_half.le hu hst,
        windowCoords_of_sameTime W.lt_half.le hu' hst'] at e
      obtain rfl := Hd.injective hu hu' e
      exact hst.symm.trans hst'
    have key : windowCoords b γ k₀ s₀ η f k s = b.coords (γ k s) ∧
        windowCoords b γ k₀ s₀ η f k' s' = b.coords (γ k' s') := by
      have aux : ∀ {k k' : Fin n ⊕ Fin m} {s s' : ℝ}, s ∈ times k → s' ∈ times k' →
          (γ k' s').proj.1 ∈ b.range →
          (windowCoords b γ k₀ s₀ η f k s).1 = (windowCoords b γ k₀ s₀ η f k' s').1 →
          ¬(InWindow k₀ s₀ η k s ∧ InWindow k₀ s₀ η k' s') →
          windowCoords b γ k₀ s₀ η f k s = b.coords (γ k s) := by
        intro k k' s s' hs hs' hr e hw
        by_contra hne
        have hin : InWindow k₀ s₀ η k s := by_contra fun h => hne (windowCoords_of_not h)
        have hout : ¬InWindow k₀ s₀ η k' s' := fun h => hw ⟨hin, h⟩
        refine hout (W.separated k' s' hs' hr ?_)
        rw [← windowCoords_of_not (f := f) hout, ← e]
        exact (Hd.mem_ball W hT hne).2.2
      exact ⟨aux hs hs' (b.strip_subset_range _ _ hm') e hw,
        aux hs' hs (b.strip_subset_range _ _ hm) e.symm fun h => hw h.symm⟩
    rw [key.1, key.2] at e
    refine hT.sameTime_of_proj_eq hs hs' ?_
    rw [← b.thick_thickInv (b.strip_subset_range _ _ hm),
      ← b.thick_thickInv (b.strip_subset_range _ _ hm')]
    exact congrArg b.thick e
  · by_cases hw : InWindow k₀ s₀ η k s
    · obtain ⟨u, hu, rfl, j, rfl, hj⟩ := hw
      have hev : (fun x => (windowCoords b γ k₀ s₀ η f k₀ x).1) =ᶠ[𝓝 (s₀ + u + j)]
          fun x => (f (x - (s₀ + j))).1 := by
        filter_upwards [(show ContinuousAt (fun x : ℝ => x - (s₀ + j)) (s₀ + u + j) by
          fun_prop).preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa [add_assoc] using hu))]
          with x hx
        exact congrArg Prod.fst
          (windowCoords_of_sameTime W.lt_half.le hx ⟨rfl, j, by ring, hj⟩)
      rw [hev.deriv_eq, deriv_comp_sub_const (fun x => (f x).1) (s₀ + j),
        show s₀ + u + j - (s₀ + j) = u by ring,
        windowCoords_of_sameTime W.lt_half.le hu ⟨rfl, j, rfl, hj⟩]
      exact Hd.independent u hu
    · have hev : (fun x => (windowCoords b γ k₀ s₀ η f k x).1) =ᶠ[𝓝 s]
          fun x => (b.coords (γ k x)).1 :=
        (Hd.eventually_windowCoords_eq W hT hw).mono fun x hx => congrArg Prod.fst hx
      rw [hev.deriv_eq, windowCoords_of_not hw]
      exact (b.linearIndependent_curve_iff (hT.contMDiffAt hs) (b.strip_subset_range _ _ hm)).2
        (hT.independent hs)

/-- The changed strands form a tangle. -/
lemma isTangle : IsTangle (windowStrands b γ k₀ s₀ η q R f) :=
  (Hd.isStripData W hT).isTangle hT

/-- Outside the window a point stays. -/
lemma eq_self (hs : s ∈ times k) (h : ¬InWindow k₀ s₀ η k s) :
    windowStrands b γ k₀ s₀ η q R f k s = γ k s := by
  by_cases hr : (γ k s).proj.1 ∈ b.range
  · rw [windowStrands, (Hd.isStripData W hT).eq_point hs hr, windowCoords_of_not h,
      b.point_coords hr]
  · exact IsStripData.eq_self fun hm => hr (b.strip_subset_range _ _ hm)

/-- Near a time outside the window the strand stays. -/
lemma eventually_eq_self (hs : s ∈ innerTimes k) (hr : (γ k s).proj.1 ∈ b.range)
    (h : ¬InWindow k₀ s₀ η k s) :
    ∀ᶠ x in 𝓝 s, windowStrands b γ k₀ s₀ η q R f k x = γ k x := by
  filter_upwards [Hd.eventually_windowCoords_eq W hT h,
    (Hd.isStripData W hT).eventually_eq_point hT hs hr] with x hx hx'
  rw [windowStrands, hx'.2.2, hx, b.point_coords hx'.2.1]

/-- The coordinates in the window are those of `f`. -/
lemma coords_eq {u : ℝ} (hu : u ∈ Ioo (-η) η) :
    windowCurve b (windowStrands b γ k₀ s₀ η q R f) k₀ s₀ u = f u := by
  obtain ⟨hi, hr⟩ := W.mem u (Ioo_subset_Icc_self hu)
  rw [windowCurve, windowStrands, (Hd.isStripData W hT).coords_eq (innerTimes_subset_times _ hi) hr,
    windowCoords_of_sameTime W.lt_half.le hu (.refl _ _)]

/-- The window persists. -/
lemma isWindowAt : IsWindowAt b (windowStrands b γ k₀ s₀ η q R f) k₀ s₀ η q R := by
  refine ⟨W.pos, W.lt_half, W.radius_pos, fun u hu => ?_, W.height, fun k s hs hr hd => ?_⟩
  · obtain ⟨hi, hr⟩ := W.mem u hu
    exact ⟨hi, ((Hd.isStripData W hT).mem_range_iff (innerTimes_subset_times _ hi)).2 hr⟩
  · by_contra hw
    rw [Hd.eq_self W hT hs hw] at hr hd
    exact hw (W.separated k s hs hr hd)

end IsWindowData

omit W Hd in
/-- Around an inner time over a band there are small windows. -/
theorem exists_isWindowAt (hs : s₀ ∈ innerTimes k₀) (hr : (γ k₀ s₀).proj.1 ∈ b.range)
    {η₀ ε : ℝ} (hη₀ : 0 < η₀) (hε : 0 < ε) :
    ∃ η R, η ≤ η₀ ∧ R ≤ ε ∧ IsWindowAt b γ k₀ s₀ η (b.coords (γ k₀ s₀)).1 R := by
  set q := (b.coords (γ k₀ s₀)).1 with hq
  have hc : ContinuousAt (fun u => (γ k₀ (s₀ + u)).proj.1) 0 :=
    (((hT.continuousWithinAt_base (innerTimes_subset_times _ hs)).continuousAt
      (mem_of_superset ((isOpen_innerTimes k₀).mem_nhds hs) (innerTimes_subset_times k₀)))
      ).comp_of_eq (continuous_const.add continuous_id).continuousAt (add_zero s₀)
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), s₀ + u ∈ innerTimes k₀ ∧ (γ k₀ (s₀ + u)).proj.1 ∈ b.range :=
    (((continuous_const.add continuous_id).tendsto' 0 s₀ (add_zero s₀)).eventually
      ((isOpen_innerTimes k₀).mem_nhds hs)).and
      (hc.eventually_mem (b.isOpen_range.mem_nhds (by simpa using hr)))
  obtain ⟨r, hr0, hrball⟩ := Metric.eventually_nhds_iff.1 hev
  set η := min η₀ (min (r / 2) (1 / 4))
  have hη : 0 < η := by positivity
  have hηr : η ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  set Z : Fin n ⊕ Fin m → Set ℝ := fun k =>
    {s | (s ∈ Icc (0 : ℝ) 1 ∧ (γ k s).proj.1 ∈ b.strip (q.1 - 1) (q.1 + 1)) ∧
      ¬InWindow k₀ s₀ η k s}
  have hZ : ∀ k, IsCompact (Z k) := fun k => by
    refine isCompact_Icc.of_isClosed_subset (IsClosed.inter
      (ContinuousOn.preimage_isClosed_of_isClosed (f := fun u => (γ k u).proj.1) (fun s hs =>
        (hT.continuousWithinAt_base (Icc_subset_times k hs)).mono (Icc_subset_times k))
        isClosed_Icc (b.isClosed_strip _ _)) ?_) fun s hs => hs.1.1
    refine isClosed_compl_iff.2 ?_
    refine isOpen_iff_mem_nhds.2 fun s ⟨u, hu, hk, j, hsj, hj⟩ => ?_
    subst hk hsj
    filter_upwards [(show ContinuousAt (fun x : ℝ => x - (s₀ + j)) (s₀ + u + j) by
      fun_prop).preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa [add_assoc] using hu))] with x hx
    exact ⟨_, hx, rfl, j, by ring, hj⟩
  set K := ⋃ k, (fun s => (b.coords (γ k s)).1) '' Z k
  have hK : IsClosed K := IsCompact.isClosed <| isCompact_iUnion fun k =>
    (hZ k).image_of_continuousOn fun s hs => ((hT.contDiffAt_coords (Icc_subset_times k hs.1.1)
      (b.strip_subset_range _ _ hs.1.2)).continuousAt.fst).continuousWithinAt
  have hqK : q ∉ K := by
    intro h
    obtain ⟨k, s, ⟨⟨hI, hm⟩, hn⟩, e⟩ := mem_iUnion.1 h
    refine hn ⟨0, ⟨neg_lt_zero.2 hη, hη⟩, ?_⟩
    rw [add_zero]
    refine hT.sameTime_of_proj_eq (innerTimes_subset_times _ hs) (Icc_subset_times k hI) ?_
    rw [← b.thick_thickInv hr, ← b.thick_thickInv (b.strip_subset_range _ _ hm)]
    exact congrArg b.thick e.symm
  have hH : {z : ℝ × ℂ | z.2.im ∈ Ioo (0 : ℝ) 1} ∈ 𝓝 q :=
    (isOpen_Ioo.preimage (Complex.continuous_im.comp continuous_snd)).mem_nhds
      (show q.2.im ∈ Ioo (0 : ℝ) 1 from hT.height_mem (innerTimes_subset_times _ hs))
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (hK.isOpen_compl.mem_nhds hqK) hH)
  refine ⟨η, min (min R ε) 1, min_le_left _ _, (min_le_left _ _).trans (min_le_right _ _),
    hη, (((min_le_right _ _).trans (min_le_right _ _))).trans_lt (by norm_num),
    by positivity, fun u hu => hrball ?_, fun P hP => ?_, fun k s hs hrs hd => ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · refine (hball (a := (q.1, P)) ?_).2
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_self]
    exact max_le hR.le (hP.trans ((min_le_left _ _).trans (min_le_left _ _)))
  · by_contra hn
    obtain ⟨s', hs', hst⟩ := hT.exists_sameTime_mem_Ico hs hrs
    have he := hT.eq_of_sameTime hst
    have hn' : ¬InWindow k₀ s₀ η k s' := fun ⟨u, hu, h⟩ => hn ⟨u, hu, h.trans hst⟩
    refine (hball (Metric.mem_closedBall.2 (hd.trans ((min_le_left _ _).trans (min_le_left _ _))))
      ).1 (mem_iUnion.2 ⟨k, s', ⟨⟨Ico_subset_Icc_self hs', ?_⟩, hn'⟩, by rw [he]⟩)
    rw [← he]
    exact b.mem_strip.2 ⟨hrs, (level_mem_of_dist_le (hd.trans (min_le_right _ _))).1⟩

end Canon.Skein
