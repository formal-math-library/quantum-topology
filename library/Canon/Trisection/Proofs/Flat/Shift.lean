/-
Parallels of the meridians near the crossings with what is seen from above.
-/
import Canon.Trisection.Proofs.Evaluation.PlumbingCoords
import Canon.Trisection.Proofs.Flat.Reading

/-!
# Parallels near the crossings

A parallel of a meridian close to it runs, where it is seen from above, along a line of constant
second coordinate.  Hence it crosses curves seen from above once next to each of their crossings
with the meridian, after it along a strand of sign `1`, in the same order and nowhere else.

## Main definitions

* `HandleCalculus.Flat.IsShift`: the crossings with the parallels at a small distance.

## Main results

* `HandleCalculus.Flat.exists_isShift`: they exist.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace HandleCalculus.Flat

open Canon Canon.SurgeryDiagram
open Canon.RegularFunction (incl unitLoop)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem abs_lt_half {δ : ℝ} (h : |δ| ≤ 1 / 8) : |δ| < 1 / 2 :=
  h.trans_lt (by norm_num)

/-- Close to the meridian a parallel keeps off the ends of the chart. -/
theorem abs_parallelPoint_lt {δ : ℝ} (hδ : |δ| ≤ 1 / 8) (t : ℝ) :
    |(parallelPoint δ t).2.1| < 3 / 4 := by
  refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
  rw [sq_parallelPoint (abs_lt_half hδ)]
  obtain ⟨h0, h1⟩ := parallelLevel_mem δ t
  have hw : parallelLevel δ t * weight (holeDist δ (parallelLevel δ t)) ≤ parallelLevel δ t :=
    mul_le_of_le_one_right h0 (weight_le_one _)
  have hs : 48 / 100 ≤ holeHalf δ :=
    (Real.le_sqrt (by norm_num) (by nlinarith [sq_abs δ, abs_nonneg δ])).2
      (by nlinarith [sq_abs δ, abs_nonneg δ])
  rw [rimLevel] at h1
  rw [potential]
  linarith

/-- The velocity of a parallel is from left to right near the edge. -/
theorem deriv_parallelPoint_pos {δ : ℝ} (hδ : |δ| < 1 / 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hy : parallelLevel δ t < 3 / 8) : 0 < (deriv (parallelPoint δ) t).2.1 := by
  have hP : ContDiff ℝ ∞ (parallelPoint δ) :=
    contDiff_parallelPoint contDiff_const contDiff_id fun _ => hδ
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_components (hP.differentiable (by simp) t).hasDerivAt
  have hc : Continuous (parallelLevel δ) := by unfold parallelLevel; fun_prop
  have hU : ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) 1 ∧ parallelLevel δ s ≤ 3 / 8 :=
    (isOpen_Ioo.eventually_mem ht).and
      ((hc.continuousAt.eventually (gt_mem_nhds hy)).mono fun _ h => h.le)
  have e1 : (deriv (parallelPoint δ) t).1 = 0 := h1.unique (hasDerivAt_const t δ)
  have e3 : (deriv (parallelPoint δ) t).2.2 = 0 :=
    h3.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (hU.mono fun s hs => parallelPoint_height_eq_zero hδ hs.2))
  refine lt_of_le_of_ne ?_ fun e => deriv_parallelPoint_ne_zero hδ t
    (Prod.ext e1 (Prod.ext e.symm e3))
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 h2) ?_
  filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with s hs hne
  rw [slope_def_field]
  rcases (show s ≠ t from hne).lt_or_gt with h | h
  · exact div_nonneg_of_nonpos (sub_nonpos.2 (not_lt.1 fun h' => lt_asymm h
      (lt_of_parallelPoint_lt hδ ht hs.1 hy.le hs.2 h'))) (by linarith)
  · exact div_nonneg (sub_nonneg.2 (not_lt.1 fun h' => lt_asymm h
      (lt_of_parallelPoint_lt hδ hs.1 ht hs.2 hy.le h'))) (by linarith)

variable {n : ℕ} {w : BraidWord (n + 1)} {N : ℕ} {σ : Fin N → Fin (codeWord w).length}
  {hσ : Injective σ} {i : Fin N} {z : (surfaceFunction w).ZeroSet} {δ : ℝ}

/-- The coordinates along a parallel close to the meridian. -/
theorem coord_parallel (hδ : |δ| ≤ 1 / 8) (t : ℝ) :
    (charts w σ hσ).coord i (incl (parallel w (σ i) (abs_lt_half hδ) t)) =
      (-4 * (parallelPoint δ t).2.1, 8 / 5 * δ) :=
  coord_eq_of_eq (x := incl (parallel w (σ i) (abs_lt_half hδ) t))
    (h := (parallelPoint δ t).2.2) rfl (hδ.trans_lt (by norm_num)) (abs_parallelPoint_lt hδ t)

/-- Where it is seen in the strip below, a line of constant second coordinate is a parallel. -/
theorem exists_parallel_eq (hv : IsVisible w (incl z)) (hδ : |δ| ≤ 1 / 8)
    (hm : incl z ∈ (charts w σ hσ).over i 1) (hlt : incl z 2 < handleScale / 2)
    (hc : ((charts w σ hσ).coord i (incl z)).2 = 8 / 5 * δ) :
    ∃ t ∈ Ioo (0 : ℝ) 1, parallel w (σ i) (abs_lt_half hδ) t = z ∧
      parallelLevel δ t < 3 / 8 := by
  obtain ⟨h1, -, he⟩ := exists_of_mem_over (by norm_num) hm
  rw [hc, show (5 : ℝ) / 8 * (8 / 5 * δ) = δ by ring] at he
  set u := ((charts w σ hσ).coord i (incl z)).1
  rw [abs_le] at h1
  have hu : |(-u / 4)| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hd8 := abs_le.1 hδ
  have hsh := hv.isShown he (by dsimp only; linarith)
  have h0 : incl z 2 / handleScale = 0 := (hsh.eq_zero_or_high hu).resolve_right fun h => by
    have h' := h.1
    simp only [lt_div_iff₀ handleScale_pos] at h'
    linarith [handleScale_pos]
  have hq := hsh.abs_lt_quarter hu h0 (hδ.trans (by norm_num))
  have hq' := abs_lt.1 hq
  have hy : incl z 2 / handleScale + (-u / 4) ^ 2 < 1 / 16 := by
    rw [h0, zero_add]
    nlinarith [hq'.1, hq'.2]
  obtain ⟨t, ht, e⟩ := exists_parallelPoint_eq (abs_lt_half hδ) hsh.1
    (hy.trans_le (le_trans (by norm_num) (half_le_rimLevel δ)))
  refine ⟨t, ht, RegularFunction.isEmbedding_incl.injective ?_, ?_⟩
  · rw [incl_parallel, e]
    exact he.symm
  · have hlev := parallelPoint_level δ t
    rw [e] at hlev
    linarith

/-- Near a parameter a condition holds on all small intervals about it. -/
theorem eventually_window {P : ℝ → Prop} {a : ℝ} (h : ∀ᶠ t in 𝓝 a, P t) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t, |t - a| ≤ η → P t := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with η hη t ht
  exact hP (lt_of_le_of_lt (by rwa [Real.dist_eq]) hη.2)

/-- A small positive level is taken once about a zero with non-zero derivative, after it where
the function increases. -/
theorem exists_level {v v' : ℝ → ℝ} {a η c : ℝ} (hη : 0 < η)
    (hd : ∀ t, |t - a| ≤ η → HasDerivAt v (v' t) t ∧ 0 < v' t * v' a) (h0 : v a = 0) (hc : 0 < c)
    (hl : c < |v (a - η)|) (hr : c < |v (a + η)|) :
    ∃ t, |t - a| < η ∧ v t = c ∧ (a < t ↔ 0 < v' a) ∧
      ∀ s, |s - a| ≤ η → v s = c → s = t := by
  have hI : ∀ t, t ∈ Icc (a - η) (a + η) ↔ |t - a| ≤ η := fun t => by
    rw [abs_le, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hcont : ContinuousOn v (Icc (a - η) (a + η)) := fun t ht =>
    (hd t ((hI t).1 ht)).1.continuousAt.continuousWithinAt
  have hsgn := (hd a (by simpa using hη.le)).2
  rcases lt_trichotomy (v' a) 0 with hneg | h0' | hpos
  · have hanti : StrictAntiOn v (Icc (a - η) (a + η)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun t ht => by
        obtain ⟨hdt, hs⟩ := hd t ((hI t).1 (interior_subset ht))
        rw [hdt.deriv]
        exact (neg_iff_neg_of_mul_pos hs).2 hneg
    have hle : 0 ≤ v (a - η) :=
      h0 ▸ (hanti.antitoneOn ((hI _).2 (by simp [abs_of_pos hη])) ((hI _).2 (by simp [hη.le]))
        (by linarith))
    rw [abs_of_nonneg hle] at hl
    obtain ⟨t, ht, htc⟩ := intermediate_value_Ioo' (show a - η ≤ a by linarith)
      (hcont.mono (Icc_subset_Icc_right (by linarith))) ⟨h0.trans_lt hc, hl⟩
    refine ⟨t, abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, htc,
      iff_of_false (by linarith [ht.2]) hneg.not_gt, fun s hs hsc => ?_⟩
    exact hanti.injOn ((hI s).2 hs) ⟨ht.1.le, by linarith [ht.2]⟩ (hsc.trans htc.symm)
  · simp [h0'] at hsgn
  · have hmono : StrictMonoOn v (Icc (a - η) (a + η)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun t ht => by
        obtain ⟨hdt, hs⟩ := hd t ((hI t).1 (interior_subset ht))
        rw [hdt.deriv]
        exact (pos_iff_pos_of_mul_pos hs).2 hpos
    have hle : 0 ≤ v (a + η) :=
      h0 ▸ (hmono.monotoneOn ((hI _).2 (by simp [hη.le])) ((hI _).2 (by simp [abs_of_pos hη]))
        (by linarith))
    rw [abs_of_nonneg hle] at hr
    obtain ⟨t, ht, htc⟩ := intermediate_value_Ioo (show a ≤ a + η by linarith)
      (hcont.mono (Icc_subset_Icc_left (by linarith))) ⟨h0.trans_lt hc, hr⟩
    refine ⟨t, abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, htc,
      iff_of_true (by linarith [ht.1]) hpos, fun s hs hsc => ?_⟩
    exact hmono.injOn ((hI s).2 hs) ⟨by linarith [ht.1], ht.2.le⟩ (hsc.trans htc.symm)

variable {p q g : ℕ} {σ : Fin (p + q) → Fin (codeWord w).length} {hσ : Injective σ}
  {γ : Fin g → SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet}
  {hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range}

/-- The parameters `shift` are those of the crossings with the parallels at `δ` of the meridians
of the dotted handles: within `η` of the crossings with the meridians, after them for the sign
`1`, and in the same order along the parallels. -/
structure IsShift (hσ : Injective σ)
    (γ : Fin g → SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet) (F : HandleForm p q g)
    (place : F.Meet → Fin g × ℝ) (δ η : ℝ) (shift : (Σ i, Fin (F.r i)) → ℝ) : Prop where
  /-- The parallels are on the positive side. -/
  pos : 0 < δ
  /-- They are close to the meridians. -/
  abs_le : |δ| ≤ 1 / 8
  /-- The window is a window. -/
  eta_pos : 0 < η
  /-- The windows about meetings of one curve are apart. -/
  gap : ∀ x y, (place x).1 = (place y).1 → x ≠ y → 2 * η < |(place x).2 - (place y).2|
  /-- They lie within one period. -/
  lt_one : ∀ x, (place x).2 + 2 * η < 1
  /-- The crossings are in the windows. -/
  near : ∀ v, |shift v - (place (.inr v)).2| < η
  /-- They come after the meridian for the sign one. -/
  after_iff : ∀ v, (place (.inr v)).2 < shift v ↔ F.signW v = 1
  /-- They are over the unit square, below the level and on the line of the parallel. -/
  mem : ∀ v, incl (γ (place (.inr v)).1 (shift v)) ∈ (charts w σ hσ).over (dottedHandle v.1) 1 ∧
    incl (γ (place (.inr v)).1 (shift v)) 2 < handleScale / 2 ∧
    ((charts w σ hσ).coord (dottedHandle v.1)
      (incl (γ (place (.inr v)).1 (shift v)))).2 = 8 / 5 * δ
  /-- The curves cross the line. -/
  deriv_ne : ∀ v, (deriv (fun t => (charts w σ hσ).coord (dottedHandle v.1)
      (incl (γ (place (.inr v)).1 t))) (shift v)).2 ≠ 0
  /-- They cross it in the direction of the sign. -/
  sign_iff : ∀ v, 0 < (deriv (fun t => (charts w σ hσ).coord (dottedHandle v.1)
      (incl (γ (place (.inr v)).1 t))) (shift v)).2 ↔ F.signW v = 1
  /-- They are listed along the parallel. -/
  anti : ∀ i, StrictAnti fun l => ((charts w σ hσ).coord (dottedHandle i)
    (incl (γ (place (.inr ⟨i, l⟩)).1 (shift ⟨i, l⟩)))).1
  /-- There are no others. -/
  complete : ∀ j t i, γ j t ∈ (parallel w (σ (dottedHandle i)) (abs_lt_half abs_le)).range →
    ∃ l, (place (.inr ⟨i, l⟩)).1 = j ∧ ∃ m : ℤ, t = shift ⟨i, l⟩ + m

variable {F : HandleForm p q g} {place : F.Meet → Fin g × ℝ}

/-- Curves read from above have crossings with parallels close to the meridians. -/
theorem exists_isShift (hR : IsPlumbedReading (charts w σ hσ) (curvesLink γ hγ) F place)
    (hvis : ∀ j, (γ j).range ⊆ visibleSet w) :
    ∃ δ η shift, IsShift hσ γ F place δ η shift := by
  set P := charts w σ hσ
  have hv : ∀ j t, IsVisible w (incl (γ j t)) := fun j t => hvis j ⟨t, rfl⟩
  let a : (Σ i, Fin (F.r i)) → ℝ := fun v => (place (.inr v)).2
  let κ : (Σ i, Fin (F.r i)) → Fin g := fun v => (place (.inr v)).1
  let c : (Σ i, Fin (F.r i)) → ℝ → ℝ × ℝ := fun v t =>
    P.coord (dottedHandle v.1) (incl (γ (κ v) t))
  have hmem : ∀ v, incl (γ (κ v) (a v)) ∈ P.alphaArc (dottedHandle v.1) := hR.mem_dotted
  have h2 : ∀ i {x : E3}, x ∈ P.over i 1 → x ∈ P.over i 2 := fun i x ⟨z, hz, e⟩ =>
    ⟨z, prod_mono (Icc_subset_Icc (by norm_num) (by norm_num))
      (Icc_subset_Icc (by norm_num) (by norm_num)) hz, e⟩
  have hcd : ∀ v, ContDiffAt ℝ ∞ (c v) (a v) := fun v =>
    IsPlumbed.contDiffAt_coord (M := curvesLink γ hγ) (h2 _ (hmem v).1)
  have hne : ∀ v, (deriv (c v) (a v)).2 ≠ 0 := fun v => hR.transverse_alpha _ _ _ (hmem v)
  -- what holds near a crossing with a meridian
  have hnear : ∀ v, ∀ᶠ t in 𝓝 (a v), incl (γ (κ v) t) ∈ P.over (dottedHandle v.1) 1 ∧
      incl (γ (κ v) t) 2 < handleScale / 2 ∧
      HasDerivAt (fun s => (c v s).2) (deriv (c v) t).2 t ∧
      0 < (deriv (c v) t).2 * (deriv (c v) (a v)).2 := by
    intro v
    set i := dottedHandle (p := p) v.1
    have hin : P.coord i (incl (γ (κ v) (a v))) ∈ openSquare 1 := by
      have h0 : (P.coord i (incl (γ (κ v) (a v)))).2 = 0 := (hmem v).2.1
      refine ⟨abs_lt.1 (hR.isPlumbed.below_strip i (κ v) (a v) (h2 _ (hmem v).1) (hmem v).2.2
        ?_), ?_⟩
      · show |(P.coord i (incl (γ (κ v) (a v)))).2| ≤ 1
        rw [h0, abs_zero]; exact zero_le_one
      · rw [h0]; norm_num
    have hcont : Continuous fun t => incl (γ (κ v) t) :=
      ((curvesLink γ hγ).smooth (κ v)).continuous
    have hcoord : ContinuousAt (c v) (a v) := (hcd v).continuousAt
    have himg : curveShadow (fun t => incl (γ (κ v) t)) (a v) ∈ P.map i '' openSquare 3 :=
      image_mono (PlumbingCharts.closedSquare_subset (by norm_num)) (h2 _ (hmem v).1)
    have hsh : Continuous (curveShadow fun t => incl (γ (κ v) t)) := by
      unfold curveShadow; fun_prop
    filter_upwards [hsh.continuousAt.eventually ((P.isOpen_image i).mem_nhds himg),
      hcoord.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hin),
      ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp hcont).continuousAt.eventually
        (gt_mem_nhds (show incl (γ (κ v) (a v)) 2 < handleScale / 2 from (hmem v).2.2)),
      ((hcd v).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp),
      ((((hcd v).fderiv_right (m := (0 : WithTop ℕ∞)) (by simp)).continuousAt.clm_apply
        (continuousAt_const (y := (1 : ℝ)))).snd.mul continuousAt_const).eventually
          (lt_mem_nhds (mul_self_pos.2 (hne v)))] with t himg' hco hz hdiff hsign
    obtain ⟨z, hz3, hzt⟩ := himg'
    have e : c v t = z := by
      show P.inv i _ = z
      rw [show ((incl (γ (κ v) t)) 0, (incl (γ (κ v) t)) 1) = P.map i z from hzt.symm,
        P.inv_map i z hz3]
    rw [e] at hco
    exact ⟨⟨z, ⟨Ioo_subset_Icc_self hco.1, Ioo_subset_Icc_self hco.2⟩, hzt⟩, hz,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hdiff.differentiableAt (by simp)).hasDerivAt, hsign⟩
  -- the first coordinates of different crossings are told apart
  have hsep : ∀ v, ∀ᶠ t in 𝓝 (a v), ∀ l : Fin (F.r v.1),
      (v.2 < l → ((c v (a v)).1 + (c ⟨v.1, l⟩ (a ⟨v.1, l⟩)).1) / 2 < (c v t).1) ∧
      (l < v.2 → (c v t).1 < ((c v (a v)).1 + (c ⟨v.1, l⟩ (a ⟨v.1, l⟩)).1) / 2) := fun v => by
    refine eventually_all.2 fun l => ?_
    have hlt := hR.dotted_lt v.1
    have hcc : ContinuousAt (fun t => (c v t).1) (a v) := (hcd v).continuousAt.fst
    refine (eventually_imp_distrib_left.2 fun h => hcc.eventually (lt_mem_nhds ?_)).and
      (eventually_imp_distrib_left.2 fun h => hcc.eventually (gt_mem_nhds ?_))
    · have h' : (c ⟨v.1, l⟩ (a ⟨v.1, l⟩)).1 < (c v (a v)).1 := hlt h
      linarith
    · have h' : (c v (a v)).1 < (c ⟨v.1, l⟩ (a ⟨v.1, l⟩)).1 := hlt h
      linarith
  -- the windows
  have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧
      (∀ x y, (place x).1 = (place y).1 → x ≠ y → 2 * η < |(place x).2 - (place y).2|) ∧
      (∀ x, (place x).2 + 2 * η < 1) ∧ ∀ v t, |t - a v| ≤ η →
        (incl (γ (κ v) t) ∈ P.over (dottedHandle v.1) 1 ∧ incl (γ (κ v) t) 2 < handleScale / 2 ∧
          HasDerivAt (fun s => (c v s).2) (deriv (c v) t).2 t ∧
          0 < (deriv (c v) t).2 * (deriv (c v) (a v)).2) ∧
        ∀ l : Fin (F.r v.1),
          (v.2 < l → ((c v (a v)).1 + (c ⟨v.1, l⟩ (a ⟨v.1, l⟩)).1) / 2 < (c v t).1) ∧
          (l < v.2 → (c v t).1 < ((c v (a v)).1 + (c ⟨v.1, l⟩ (a ⟨v.1, l⟩)).1) / 2) := by
    refine (eventually_nhdsWithin_of_forall fun η h => mem_Ioi.1 h).and
      ((eventually_all.2 fun x => eventually_all.2 fun y => ?_).and
        ((eventually_all.2 fun x => ?_).and (eventually_all.2 fun v =>
          eventually_window ((hnear v).and (hsep v)))))
    · refine eventually_imp_distrib_left.2 fun hj => eventually_imp_distrib_left.2 fun hxy => ?_
      have hne' : 0 < |(place x).2 - (place y).2| :=
        abs_pos.2 (sub_ne_zero.2 fun e => hxy (hR.injective (Prod.ext hj e)))
      filter_upwards [Ioo_mem_nhdsGT (half_pos hne')] with η h
      linarith [h.2]
    · have := (hR.place_mem x).2
      filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 this))] with η h
      linarith [h.2]
  obtain ⟨η, hη0, hgap, hone, hwin⟩ := hη.exists
  -- off the windows the curves keep off the meridians, hence off parallels close to them
  let T : Fin g → Fin q → Set ℝ := fun j i => Icc 0 1 ∩
    ⋂ (l : Fin (F.r i)) (_ : κ ⟨i, l⟩ = j) (m : ℤ), (Ioo (a ⟨i, l⟩ - η + m) (a ⟨i, l⟩ + η + m))ᶜ
  have hT : ∀ j i, IsCompact (T j i) := fun j i => isCompact_Icc.inter_right
    (isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_iInter fun m =>
      isOpen_Ioo.isClosed_compl)
  have hfar : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ j i, ∀ x ∈ T j i ×ˢ Icc (0 : ℝ) 1,
      handlePoint w (σ (dottedHandle i)) (parallelPoint δ x.2) ≠ incl (γ j x.1) := by
    refine eventually_all.2 fun j => eventually_all.2 fun i =>
      ((hT j i).prod isCompact_Icc).eventually_forall_of_forall_eventually fun x hx => ?_
    have hf : Continuous fun z : ℝ × (ℝ × ℝ) =>
        handlePoint w (σ (dottedHandle i)) (parallelPoint z.1 z.2.2) := by
      refine (contDiff_handlePoint w _).continuous.comp ?_
      have := contDiff_tubeFactor.continuous
      unfold parallelPoint parallelFactor parallelLevel rimLevel holeHalf
      fun_prop
    have hg : Continuous fun z : ℝ × (ℝ × ℝ) => incl (γ j z.2.1) :=
      ((curvesLink γ hγ).smooth j).continuous.comp (by fun_prop)
    refine (isOpen_ne_fun hf hg).eventually_mem (x := ((0 : ℝ), x)) fun e => ?_
    simp only [parallelPoint_zero] at e
    have hk : γ j x.1 ∈ ((handledSphere w).meridian (σ (dottedHandle i))).range :=
      ⟨x.2, RegularFunction.isEmbedding_incl.injective e⟩
    rw [← mem_alphaArc_iff (hσ := hσ) (hv j x.1)] at hk
    have hfr : γ j (Int.fract x.1) = γ j x.1 := by
      simpa only [Int.fract, mul_one] using (γ j).periodic.sub_int_mul_eq ⌊x.1⌋ (x := x.1)
    obtain ⟨y, hy⟩ := (hR.exists_iff j _ ⟨Int.fract_nonneg x.1, Int.fract_lt_one x.1⟩).2
      (.inl ⟨dottedHandle i, show incl (γ j (Int.fract x.1)) ∈ _ by rw [hfr]; exact hk⟩)
    have hk' : incl (γ (place y).1 (place y).2) ∈ P.alphaArc (dottedHandle i) := by
      rw [hy]; show incl (γ j (Int.fract x.1)) ∈ _; rw [hfr]; exact hk
    rcases y with (b | b) | ⟨i', l⟩
    · exact absurd (congrArg Fin.val (eq_of_mem_over (hR.mem_alpha b).1 hk'.1))
        (by simp; omega)
    · exact notMem_betaArc_of_mem_alphaArc hk' (hR.mem_beta b)
    · obtain rfl : i' = i :=
        Fin.natAdd_injective _ _ (eq_of_mem_over (hR.mem_dotted ⟨i', l⟩).1 hk'.1)
      have hxT := hx.1.2
      simp only [mem_iInter] at hxT
      refine hxT l (congrArg Prod.fst hy) ⌊x.1⌋ ?_
      have ha : a ⟨i', l⟩ = Int.fract x.1 := congrArg Prod.snd hy
      rw [ha, Int.fract]
      constructor <;> linarith
  have hend : ∀ v b, |b - a v| = η → (c v b).2 ≠ 0 := by
    intro v b hb h0
    have hz : (c v (a v)).2 = 0 := (hmem v).2.1
    have hd : ∀ t ∈ uIcc (a v) b, HasDerivAt (fun s => (c v s).2) (deriv (c v) t).2 t ∧
        0 < (deriv (c v) t).2 * (deriv (c v) (a v)).2 := fun t ht =>
      (hwin v t ((abs_sub_left_of_mem_uIcc ht).trans hb.le)).1.2.2
    have hab : a v ≠ b := fun e => by rw [e, sub_self, abs_zero] at hb; linarith
    rcases hab.lt_or_gt with h | h
    · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_zero h
        (fun t ht => (hd t (Icc_subset_uIcc ht)).1.continuousAt.continuousWithinAt)
        (hz.trans h0.symm) fun t ht => (hd t (Icc_subset_uIcc (Ioo_subset_Icc_self ht))).1
      simpa [he] using (hd t (Icc_subset_uIcc (Ioo_subset_Icc_self ht))).2
    · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_zero h
        (fun t ht => (hd t (Icc_subset_uIcc' ht)).1.continuousAt.continuousWithinAt)
        (h0.trans hz.symm) fun t ht => (hd t (Icc_subset_uIcc' (Ioo_subset_Icc_self ht))).1
      simpa [he] using (hd t (Icc_subset_uIcc' (Ioo_subset_Icc_self ht))).2
  have hto : Tendsto (fun δ : ℝ => 8 / 5 * δ) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) 0 0 (mul_zero _)
  have hsmall : ∀ᶠ δ in 𝓝 (0 : ℝ), |δ| ≤ 1 / 8 ∧
      (∀ v, 8 / 5 * δ < |(c v (a v - η)).2| ∧ 8 / 5 * δ < |(c v (a v + η)).2|) ∧
      ∀ j i, ∀ x ∈ T j i ×ˢ Icc (0 : ℝ) 1,
        handlePoint w (σ (dottedHandle i)) (parallelPoint δ x.2) ≠ incl (γ j x.1) :=
    ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).and <|
    (eventually_all.2 fun v =>
      (hto.eventually (gt_mem_nhds (abs_pos.2 (hend v _ (by simp [abs_of_pos hη0]))))).and
        (hto.eventually (gt_mem_nhds (abs_pos.2 (hend v _ (by simp [abs_of_pos hη0])))))).and hfar
  obtain ⟨δ, ⟨hδ8, hlevel, hoff⟩, hδ0⟩ :=
    ((hsmall.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  choose shift hs hsc hsa hsu using fun v => exists_level (v := fun t => (c v t).2)
    (v' := fun t => (deriv (c v) t).2) (a := a v) (c := 8 / 5 * δ) hη0
    (fun t ht => (hwin v t ht).1.2.2) (hmem v).2.1 (by linarith) (hlevel v).1 (hlevel v).2
  have hsgn : ∀ v, F.signW v = 1 ↔ 0 < (deriv (c v) (a v)).2 := hR.signW_eq_one
  refine ⟨δ, η, shift, ⟨hδ0, hδ8, hη0, hgap, hone, hs, fun v => (hsa v).trans (hsgn v).symm,
    fun v => ⟨(hwin v _ (hs v).le).1.1, (hwin v _ (hs v).le).1.2.1, hsc v⟩, fun v => ?_,
    fun v => ?_, fun i l l' hll => ?_, fun j t i ht => ?_⟩⟩
  · exact left_ne_zero_of_mul (hwin v _ (hs v).le).1.2.2.2.ne'
  · rw [hsgn]
    have hp := (hwin v _ (hs v).le).1.2.2.2
    exact ⟨fun h => (pos_iff_pos_of_mul_pos hp).1 h, fun h => (pos_iff_pos_of_mul_pos hp).2 h⟩
  · have h1 : _ < (c ⟨i, l⟩ (shift ⟨i, l⟩)).1 := ((hwin ⟨i, l⟩ _ (hs _).le).2 l').1 hll
    have h2 : (c ⟨i, l'⟩ (shift ⟨i, l'⟩)).1 < _ := ((hwin ⟨i, l'⟩ _ (hs _).le).2 l).2 hll
    show (c ⟨i, l'⟩ (shift ⟨i, l'⟩)).1 < (c ⟨i, l⟩ (shift ⟨i, l⟩)).1
    linarith
  · obtain ⟨s, hs'⟩ := ht
    have hper : ∀ (m : ℤ), γ j (t - m) = γ j t := fun m => by
      simpa using (γ j).periodic.sub_int_mul_eq m (x := t)
    have hfs : parallelPoint δ (Int.fract s) = parallelPoint δ s := by
      simpa only [Int.fract, mul_one] using (periodic_parallelPoint δ).sub_int_mul_eq ⌊s⌋ (x := s)
    have hnotT : Int.fract t ∉ T j i := fun hT' =>
      hoff j i (Int.fract t, Int.fract s)
        ⟨hT', Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ (by
          show handlePoint w _ (parallelPoint δ (Int.fract s)) = incl (γ j (Int.fract t))
          rw [hfs, Int.fract, hper]
          exact congrArg incl hs')
    simp only [T, mem_inter_iff, not_and, mem_iInter, not_forall, mem_compl_iff, not_not] at hnotT
    obtain ⟨l, hj, m, hm⟩ := hnotT ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    refine ⟨l, hj, ⌊t⌋ + m, ?_⟩
    have hwt : |t - ↑(⌊t⌋ + m) - a ⟨i, l⟩| ≤ η := by
      rw [Int.fract] at hm
      obtain ⟨h1, h2⟩ := hm
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have heq : (c ⟨i, l⟩ (t - ↑(⌊t⌋ + m))).2 = 8 / 5 * δ := by
      show (P.coord (dottedHandle i) (incl (γ (κ ⟨i, l⟩) _))).2 = _
      rw [show κ ⟨i, l⟩ = j from hj, hper,
        ← show parallel w (σ (dottedHandle i)) (abs_lt_half hδ8) s = γ j t from hs',
        coord_parallel hδ8]
    have := hsu ⟨i, l⟩ _ hwt heq
    linarith

end HandleCalculus.Flat

end
