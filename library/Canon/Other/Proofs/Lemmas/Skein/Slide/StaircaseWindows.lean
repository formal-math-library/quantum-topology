import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Curve
import Canon.Other.Proofs.Lemmas.Skein.Slide.StaircaseLayer

/-!
# The band sum and the staircase in the windows of their two corners

In the time of the band sum the staircase in the plumbing at the band runs with the two curves
outside two windows, `[13/30, 16/30]` and `[14/15, 31/30]`. In each window both lie in the chart
of the band: the band sum follows a cap and the staircase a corner.

## Main definitions

* `Canon.Skein.Slide.windowTime`: the time of the staircase at a time of the band sum.

## Main results

* `Canon.Skein.Slide.SlideData.sumCurve_top`, `Canon.Skein.Slide.SlideData.sumCurve_bottom`: the
  band sum in the windows.
* `Canon.Skein.Slide.SlideData.plumbStair_top`, `Canon.Skein.Slide.SlideData.plumbStair_bottom`:
  the staircase in the windows.
-/

noncomputable section

open Real Set Filter Function
open scoped ContDiff Topology

namespace Canon.Skein.Slide

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### The change of time -/

/-- The lead of the staircase over the band sum, on one period. -/
def windowShift (t : ℝ) : ℝ :=
  -t / 16 + 1 / 16 - smoothTransition (12 * (t - 11 / 25)) / 32 +
    3 / 32 * smoothTransition (20 * (t - 189 / 200))

lemma contDiff_windowShift : ContDiff ℝ ∞ windowShift := by
  have hs : ∀ a b : ℝ, ContDiff ℝ ∞ fun t : ℝ => smoothTransition (a * (t - b)) := fun a b =>
    smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  exact (((contDiff_id.neg.div_const _).add contDiff_const).sub ((hs _ _).div_const _)).add
    (contDiff_const.mul (hs _ _))

lemma windowShift_eventually : ∀ᶠ t in 𝓝 (0 : ℝ), windowShift (t + 1) = windowShift t := by
  filter_upwards [Ioo_mem_nhds (show -(1 / 250) < (0 : ℝ) by norm_num)
    (show (0 : ℝ) < 1 / 250 by norm_num)] with t ht
  simp only [windowShift,
    smoothTransition.zero_of_nonpos (show 12 * (t - 11 / 25) ≤ 0 by linarith [ht.2]),
    smoothTransition.zero_of_nonpos (show 20 * (t - 189 / 200) ≤ 0 by linarith [ht.2]),
    smoothTransition.one_of_one_le (show 1 ≤ 12 * (t + 1 - 11 / 25) by linarith [ht.1]),
    smoothTransition.one_of_one_le (show 1 ≤ 20 * (t + 1 - 189 / 200) by linarith [ht.1])]
  ring

lemma deriv_windowShift_ge (t : ℝ) : -(13 / 16) ≤ deriv windowShift t := by
  have hs : ∀ a b : ℝ, HasDerivAt (fun x : ℝ => smoothTransition (a * (x - b)))
      (deriv smoothTransition (a * (t - b)) * (a * 1)) t := fun a b =>
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id' t).sub_const b).const_mul a)
  have h : HasDerivAt windowShift _ t :=
    ((((hasDerivAt_id' t).neg.div_const 16).add_const (1 / 16)).sub
      ((hs 12 (11 / 25)).div_const 32)).add ((hs 20 (189 / 200)).const_mul (3 / 32))
  rw [h.deriv]
  have := deriv_smoothTransition_le_two (12 * (t - 11 / 25))
  have : 0 ≤ deriv smoothTransition (20 * (t - 189 / 200)) :=
    smoothTransition.monotone.deriv_nonneg
  linarith

/-- The time of the staircase at a time of the band sum. -/
def windowTime : CircleReparam where
  toFun t := t + periodicContinuation one_pos windowShift t
  smooth := contDiff_id.add
    (contDiff_periodicContinuation one_pos contDiff_windowShift windowShift_eventually)
  deriv_pos t := by
    obtain ⟨u, hu, e⟩ : ∃ u ∈ Ico (0 : ℝ) 1, u = Int.fract t :=
      ⟨_, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, rfl⟩
    have hev : periodicContinuation one_pos windowShift =ᶠ[𝓝 t]
        fun x => windowShift (x - ⌊t⌋) := by
      have hc : Tendsto (fun x : ℝ => x - (⌊t⌋ : ℝ)) (𝓝 t) (𝓝 u) := by
        rw [e]; exact (continuous_id.sub continuous_const).tendsto t
      filter_upwards [hc.eventually
        (periodicContinuation_eventuallyEq one_pos windowShift_eventually hu)] with x hx
      have ep : periodicContinuation one_pos windowShift (x - (⌊t⌋ : ℤ) * 1) =
          periodicContinuation one_pos windowShift x :=
        (periodicContinuation_periodic one_pos windowShift).sub_int_mul_eq _
      rw [mul_one] at ep
      rw [← ep, hx]
    have h : HasDerivAt (fun x => x + periodicContinuation one_pos windowShift x)
        (1 + deriv windowShift u) t := by
      refine (hasDerivAt_id' t).add (HasDerivAt.congr_of_eventuallyEq ?_ hev)
      have hd := (contDiff_windowShift.differentiable (by simp) (t - ⌊t⌋)).hasDerivAt.comp t
        ((hasDerivAt_id' t).sub_const (⌊t⌋ : ℝ))
      rw [mul_one, Int.self_sub_floor, ← e] at hd
      exact hd
    rw [h.deriv]
    linarith [deriv_windowShift_ge u]
  map_add_one t := by
    rw [periodicContinuation_periodic one_pos windowShift t]; ring

lemma windowTime_eq {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    windowTime.toFun t = t + windowShift t :=
  congrArg (t + ·) (periodicContinuation_eq one_pos _ ht)

lemma windowTime_left {t : ℝ} (ht : t ∈ Icc (1 / 30 : ℝ) (13 / 30)) :
    windowTime.toFun t = 15 / 16 * t + 1 / 16 := by
  rw [windowTime_eq ⟨by linarith [ht.1], by linarith [ht.2]⟩, windowShift,
    smoothTransition.zero_of_nonpos (show 12 * (t - 11 / 25) ≤ 0 by linarith [ht.2]),
    smoothTransition.zero_of_nonpos (show 20 * (t - 189 / 200) ≤ 0 by linarith [ht.2])]
  ring

lemma windowTime_right {t : ℝ} (ht : t ∈ Icc (16 / 30 : ℝ) (14 / 15)) :
    windowTime.toFun t = 15 / 16 * t + 1 / 32 := by
  rw [windowTime_eq ⟨by linarith [ht.1], by linarith [ht.2]⟩, windowShift,
    smoothTransition.one_of_one_le (show 1 ≤ 12 * (t - 11 / 25) by linarith [ht.1]),
    smoothTransition.zero_of_nonpos (show 20 * (t - 189 / 200) ≤ 0 by linarith [ht.2])]
  ring

lemma windowTime_bottom {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    windowTime.toFun (13 / 30 + u / 10) = 1 / 2 + bottomTime u := by
  rw [windowTime_eq ⟨by linarith [hu.1], by linarith [hu.2]⟩, windowShift,
    smoothTransition.zero_of_nonpos
      (show 20 * (13 / 30 + u / 10 - 189 / 200) ≤ 0 by linarith [hu.2]),
    show 12 * (13 / 30 + u / 10 - 11 / 25) = 6 / 5 * u - 2 / 25 by ring, bottomTime]
  ring

lemma windowTime_top {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    windowTime.toFun (14 / 15 + u / 10) = 1 + topTime u := by
  rcases lt_or_ge u (2 / 3) with h | h
  · rw [windowTime_eq ⟨by linarith [hu.1], by linarith⟩, windowShift,
      smoothTransition.one_of_one_le
        (show 1 ≤ 12 * (14 / 15 + u / 10 - 11 / 25) by linarith [hu.1]),
      show 20 * (14 / 15 + u / 10 - 189 / 200) = 2 * u - 7 / 30 by ring, topTime]
    ring
  · rw [show 14 / 15 + u / 10 = u / 10 - 1 / 15 + 1 by ring, windowTime.map_add_one,
      windowTime_eq ⟨by linarith, by linarith [hu.2]⟩, windowShift, topTime,
      smoothTransition.zero_of_nonpos
        (show 12 * (u / 10 - 1 / 15 - 11 / 25) ≤ 0 by linarith [hu.2]),
      smoothTransition.zero_of_nonpos
        (show 20 * (u / 10 - 1 / 15 - 189 / 200) ≤ 0 by linarith [hu.2]),
      smoothTransition.one_of_one_le (show 1 ≤ 2 * u - 7 / 30 by linarith)]
    ring

/-! ### The caps in the plane -/

/-- The plane part of a cap read in a window. -/
def capPlane (c : ℝ → E) (u : ℝ) : ℝ × ℝ :=
  (c (3 * u / 16 - 1 / 16) 0, c (3 * u / 16 - 1 / 16) 1)

lemma contDiff_capPlane {c : ℝ → E} (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (capPlane c) := by
  have h : ContDiff ℝ ∞ fun u : ℝ => c (3 * u / 16 - 1 / 16) :=
    hc.comp (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)
  exact ((contDiff_euclidean.1 h) 0).prodMk ((contDiff_euclidean.1 h) 1)

lemma eq_capPlane {c : ℝ → E} (h2 : ∀ u, c u 2 = 0) (u : ℝ) :
    c (3 * u / 16 - 1 / 16) = !₂[(capPlane c u).1, (capPlane c u).2, 0] := by
  ext k
  fin_cases k <;> simp [capPlane, h2]

lemma deriv_capPlane_ne_zero {c : ℝ → E} (hc : ContDiff ℝ ∞ c) (h2 : ∀ u, c u 2 = 0)
    (hne : ∀ u, deriv c u ≠ 0) (u : ℝ) : deriv (capPlane c) u ≠ 0 := by
  intro h
  have hd : HasDerivAt (fun x : ℝ => c (3 * x / 16 - 1 / 16))
      ((3 * 1 / 16 : ℝ) • deriv c (3 * u / 16 - 1 / 16)) u :=
    (hc.differentiable (by simp) _).hasDerivAt.scomp u
      ((((hasDerivAt_id' u).const_mul 3).div_const 16).sub_const (1 / 16))
  have hk : ∀ k, HasDerivAt (fun x : ℝ => c (3 * x / 16 - 1 / 16) k)
      (((3 * 1 / 16 : ℝ) • deriv c (3 * u / 16 - 1 / 16)) k) u := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt u hd
  have hp : HasDerivAt (capPlane c) _ u := (hk 0).prodMk (hk 1)
  refine hne (3 * u / 16 - 1 / 16) ?_
  have e0 := congrArg Prod.fst (hp.deriv.symm.trans h)
  have e1 := congrArg Prod.snd (hp.deriv.symm.trans h)
  have e2 := (hk 2).unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun x => h2 _))
  ext k
  fin_cases k
  · simpa using e0
  · simpa using e1
  · simpa using e2

variable {c : ℝ → E} (hc : IsBandCap c)
include hc

/-- The cap in its window: straight ends and the middle between them. -/
lemma capPlane_cases {u : ℝ} :
    (u < 1 / 3 ∧ capPlane c u = (-1, 3 * u - 2)) ∨
      (u ∈ Ico (1 / 3 : ℝ) (2 / 3) ∧ |(capPlane c u).1| ≤ 2 ∧
        (capPlane c u).2 ∈ Icc (-1 : ℝ) (-(1 / 2)) ∧
        ((capPlane c u).2 = -1 → (capPlane c u).1 = -1)) ∨
      (2 / 3 ≤ u ∧ capPlane c u = (1, 1 - 3 * u)) := by
  rcases lt_or_ge u (1 / 3) with h | h
  · refine .inl ⟨h, ?_⟩
    rw [capPlane, hc.eq_of_le _ (by linarith)]
    ext <;> simp
    ring
  rcases lt_or_ge u (2 / 3) with h' | h'
  · obtain ⟨hx, hy, hy', hxy⟩ :=
      hc.bounds (3 * u / 16 - 1 / 16) ⟨by linarith, by linarith⟩
    exact .inr (.inl ⟨⟨h, h'⟩, hx, ⟨hy, hy'⟩, hxy⟩)
  · refine .inr (.inr ⟨h', ?_⟩)
    rw [capPlane, hc.eq_of_ge _ (by linarith)]
    ext <;> simp
    ring

lemma capPlane_of_le {u : ℝ} (h : u ≤ 1 / 30) : capPlane c u = (-1, 3 * u - 2) := by
  rw [capPlane, hc.eq_of_le _ (by linarith)]
  ext <;> simp
  ring

lemma capPlane_of_ge {u : ℝ} (h : 29 / 30 ≤ u) : capPlane c u = (1, 1 - 3 * u) := by
  rw [capPlane, hc.eq_of_ge _ (by linarith)]
  ext <;> simp
  ring

/-- In the window the cap stays in the square, below the middle line. -/
lemma capPlane_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |(capPlane c u).1| ≤ 2 ∧ (capPlane c u).2 ∈ Icc (-2 : ℝ) (-(1 / 2)) ∧
      (u ∈ Icc (1 / 30 : ℝ) (29 / 30) → -(19 / 10) ≤ (capPlane c u).2) := by
  rcases capPlane_cases hc (u := u) with ⟨h, e⟩ | ⟨-, hx, ⟨hy, hy'⟩, -⟩ | ⟨h, e⟩
  · rw [e]
    exact ⟨by norm_num, ⟨by linarith [hu.1], by linarith⟩, fun hu' => by linarith [hu'.1]⟩
  · exact ⟨hx, ⟨by linarith, hy'⟩, fun _ => by linarith⟩
  · rw [e]
    exact ⟨by norm_num, ⟨by linarith [hu.2], by linarith⟩, fun hu' => by linarith [hu'.2]⟩

/-- The cap is embedded in its window. -/
lemma capPlane_injOn : InjOn (capPlane c) (Icc 0 1) := by
  suffices key : ∀ a b, a < b → capPlane c a ≠ capPlane c b by
    intro a _ b _ e
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    exacts [key a b h e, key b a h e.symm]
  intro a b hab e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  rcases capPlane_cases hc (u := a) with ⟨ha, ea⟩ | ⟨ha, -, ya, -⟩ | ⟨ha, ea⟩ <;>
    rcases capPlane_cases hc (u := b) with ⟨hb, eb⟩ | ⟨hb, -, yb, xb⟩ | ⟨hb, eb⟩
  · rw [ea, eb] at e2; linarith
  · rw [ea] at e2; linarith [yb.1]
  · rw [ea, eb] at e1; norm_num at e1
  · linarith [ha.1]
  · have := hc.injOn (show 3 * a / 16 - 1 / 16 ∈ Ico (0 : ℝ) (1 / 16) from
        ⟨by linarith [ha.1], by linarith [ha.2]⟩)
      (show 3 * b / 16 - 1 / 16 ∈ Ico (0 : ℝ) (1 / 16) from
        ⟨by linarith [hb.1], by linarith [hb.2]⟩)
      (by rw [eq_capPlane hc.apply_two, eq_capPlane hc.apply_two, e1, e2])
    linarith
  · rw [eb] at e1 e2
    obtain ⟨-, -, -, hxy⟩ :=
      hc.bounds (3 * a / 16 - 1 / 16) ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hy : (capPlane c a).2 = -1 := by linarith [ya.1]
    have := hxy hy
    simp only [capPlane] at e1
    linarith
  · linarith
  · linarith [hb.2]
  · rw [ea, eb] at e2; linarith

omit hc

/-! ### The band sum and the staircase in the windows -/

namespace SlideData

variable {S : Set E} (D : SlideData S) {d : ℝ → E}

include hc

/-- The band sum in the lower window runs along the cap. -/
lemma sumCurve_bottom (d : ℝ → E) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    D.sumCurve c d (13 / 30 + u / 10) =
      D.φ !₂[(capPlane c u).1, (capPlane c u).2, 0] := by
  rw [← eq_capPlane hc.apply_two, sumCurve, sumBand, bandSplice,
    periodicContinuation_eq one_pos _ ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  simp only [spliceRaw]
  split_ifs with h1 h2 h3
  · change D.a _ = _
    rw [hc.eq_of_le _ (by linarith), show 15 / 8 * (13 / 30 + u / 10) + 3 / 16 = 3 * u / 16 + 1 by
      ring, D.periodic_a, (D.side_a _ ⟨by linarith [hu.1], by linarith⟩).1]
    ring_nf
  · change D.φ _ = _
    ring_nf
  · change D.b _ = _
    rw [hc.eq_of_ge _ (by linarith), show 15 / 8 * (13 / 30 + u / 10) - 3 / 4 = 3 * u / 16 + 1 / 16
      by ring, (D.side_b _ ⟨by linarith, by linarith [hu.2]⟩).1]
    ring_nf
  · linarith [hu.2]

omit hc in
/-- The band sum in the upper window runs along the opposite cap. -/
lemma sumCurve_top (c : ℝ → E) (hd : IsBandCap d) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    D.sumCurve c d (14 / 15 + u / 10) =
      D.φ !₂[-(capPlane d u).1, -(capPlane d u).2, 0] := by
  rw [show !₂[-(capPlane d u).1, -(capPlane d u).2, (0 : ℝ)] = -d (3 * u / 16 - 1 / 16) by
    rw [eq_capPlane hd.apply_two]; ext k; fin_cases k <;> simp]
  rcases lt_or_ge u (2 / 3) with h | h
  · rw [sumCurve, sumBand, bandSplice,
      periodicContinuation_eq one_pos _ ⟨by linarith [hu.1], by linarith⟩]
    simp only [spliceRaw]
    split_ifs with h1 h2 h3
    · linarith [hu.1]
    · linarith [hu.1]
    · change D.b _ = _
      rw [hd.neg_of_le (show 3 * u / 16 - 1 / 16 ≤ 3 / 128 by linarith),
        show 15 / 8 * (14 / 15 + u / 10) - 3 / 4 = 3 * u / 16 + 1 by ring, D.periodic_b,
        (D.side_b _ ⟨by linarith [hu.1], by linarith⟩).1]
      ring_nf
    · change D.φ _ = _
      ring_nf
  · rw [show 14 / 15 + u / 10 = u / 10 - 1 / 15 + 1 by ring, D.periodic_sumCurve, sumCurve,
      sumBand, bandSplice,
      periodicContinuation_eq one_pos _ ⟨by linarith, by linarith [hu.2]⟩]
    simp only [spliceRaw]
    split_ifs with h1 h2 h3
    · change D.a _ = _
      rw [hd.neg_of_ge (show 5 / 128 ≤ 3 * u / 16 - 1 / 16 by linarith),
        (D.side_a _ ⟨by linarith, by linarith [hu.2]⟩).1]
      ring_nf
    all_goals linarith [hu.2]

omit hc in
/-- Between the windows the band sum runs along the first curve. -/
lemma sumCurve_left (c d : ℝ → E) {t : ℝ} (ht : t ∈ Icc (1 / 30 : ℝ) (13 / 30)) :
    D.sumCurve c d t = D.a (15 / 8 * t + 3 / 16) := by
  rw [sumCurve, sumBand, bandSplice,
    periodicContinuation_eq one_pos _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, spliceRaw,
    if_pos (by linarith [ht.2])]

omit hc in
/-- Between the windows the band sum runs along the second curve. -/
lemma sumCurve_right (c d : ℝ → E) {t : ℝ} (ht : t ∈ Icc (16 / 30 : ℝ) (14 / 15)) :
    D.sumCurve c d t = D.b (15 / 8 * t - 3 / 4) := by
  rw [sumCurve, sumBand, bandSplice,
    periodicContinuation_eq one_pos _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, spliceRaw,
    if_neg (by linarith [ht.1]), if_neg (by linarith [ht.1]), if_pos (by linarith [ht.2])]

omit hc

variable {η δ σ : ℝ} (hη : η ∈ Ioc (0 : ℝ) 2) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 256) (hσ : 0 < σ)
  (hσδ : 4 * σ < δ)
include hη hδ hδ' hσ hσδ

/-- The staircase in the upper window is the upper corner. -/
lemma plumbStair_top {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    D.plumbStair η δ σ (windowTime.toFun (14 / 15 + u / 10)) =
      D.φ !₂[(topArc σ u).1, (topArc σ u).2, topHeight η σ u] := by
  have h0 := strictMono_topTime.monotone hu.1
  have h1 := strictMono_topTime.monotone hu.2
  rw [topTime_of_le (by norm_num : (0 : ℝ) ≤ 1 / 30)] at h0
  rw [topTime_of_ge (by norm_num : (29 / 30 : ℝ) ≤ 1)] at h1
  rw [windowTime_top hu, add_comm, D.periodic_plumbStair hη δ σ,
    D.plumb_stair_top hη hδ hδ' hσ hσδ (abs_le.2 ⟨by linarith, by linarith⟩)]
  rfl

/-- The staircase in the lower window is the lower corner. -/
lemma plumbStair_bottom {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    D.plumbStair η δ σ (windowTime.toFun (13 / 30 + u / 10)) =
      D.φ !₂[(bottomArc σ u).1, (bottomArc σ u).2, 0] := by
  have h0 := strictMono_bottomTime.monotone hu.1
  have h1 := strictMono_bottomTime.monotone hu.2
  rw [bottomTime_of_le (by norm_num : (0 : ℝ) ≤ 1 / 30)] at h0
  rw [bottomTime_of_ge (by norm_num : (29 / 30 : ℝ) ≤ 1)] at h1
  rw [windowTime_bottom hu,
    D.plumb_stair_bottom hη hδ hδ' hσ hσδ (abs_le.2 ⟨by linarith, by linarith⟩)]
  rfl

/-- Between the windows the staircase runs along the first curve. -/
lemma plumbStair_left {t : ℝ} (ht : t ∈ Icc (1 / 30 : ℝ) (13 / 30)) :
    D.plumbStair η δ σ (windowTime.toFun t) = D.a (15 / 8 * t + 3 / 16) := by
  obtain ⟨t0, t1⟩ := ht
  rw [windowTime_left ⟨t0, t1⟩, D.plumb_stair_finger hη hδ hδ' hσ (by linarith)
    ⟨by linarith, by linarith⟩, show 2 * (15 / 16 * t + 1 / 16) + 1 / 16 = 15 / 8 * t + 3 / 16 by
    ring]
  rcases D.fingerPath_cases η 1 (15 / 8 * t + 3 / 16) with ⟨hlt, e⟩ | ⟨-, e⟩
  · obtain h | h := (show 15 / 8 * t + 3 / 16 ≤ 1 by linarith).lt_or_eq
    · rw [Int.fract_eq_self.2 ⟨by linarith, h⟩] at hlt
      linarith
    · rw [e, h, Int.fract_one, fingerCurve_of_ends η 1 (.inl (by norm_num : (0 : ℝ) ≤ 1 / 160)),
        show D.a 1 = D.a 0 by simpa using D.periodic_a 0,
        (D.side_a 0 ⟨le_rfl, by norm_num⟩).1]
  · exact e

/-- Between the windows the staircase runs along the second curve. -/
lemma plumbStair_right {t : ℝ} (ht : t ∈ Icc (16 / 30 : ℝ) (14 / 15)) :
    D.plumbStair η δ σ (windowTime.toFun t) = D.b (15 / 8 * t - 3 / 4) := by
  obtain ⟨t0, t1⟩ := ht
  rw [windowTime_right ⟨t0, t1⟩, D.plumb_stair_side hη hδ hσ (by linarith)
    ⟨by linarith, by linarith⟩, show 2 * (15 / 16 * t + 1 / 32) + 3 / 16 = 15 / 8 * t - 3 / 4 + 1 by
    ring, D.periodic_b]

end SlideData

end Canon.Skein.Slide

end
