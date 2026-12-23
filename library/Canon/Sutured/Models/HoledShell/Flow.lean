/-
The ascending and descending discs of the zeros of the fields on the holed shell.
-/
import Canon.Sutured.Models.HoledShell.Sutures
import Canon.Sutured.Models.ShellCircles
import Canon.Sutured.Models.ShellFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The discs of the zeros of the fields on the holed shell

The trajectory out of a south pole in the direction `u` has the axial coordinate, seen from the
centre of its sphere, equal to `tanh` and the longitude `u`; the level, or the logarithm of the
distance from the centre of the chart, is a multiple of `1 + flatTurn (tanh t)`.  By uniqueness
of trajectories these are all the trajectories from the south poles to the equator, so the
ascending discs meet the equator in two circles.  A reflection gives the descending discs.

## Main definitions

* `Sutured.HoledShell.circleMap`: the circles in the plane.

## Main results

* `Sutured.HoledShell.exists_tendsto_lowerPole_iff`,
  `Sutured.HoledShell.exists_tendsto_upperPole_iff`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace Sutured.HoledShell

open Shell (Space level axial dirCoord push edge graphCircle equatorPoint flip)

/-! ### Trajectories in space -/

theorem mdifferentiableWithinAt_of_val {c : ℝ → HoledShell} {s : Set ℝ} {t : ℝ} {w : Space}
    (h : HasDerivWithinAt (fun r => (c r).val) w s t) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c s t := by
  have hc : ContinuousWithinAt c s t :=
    isEmbedding_val.isInducing.continuousWithinAt_iff.2 h.continuousWithinAt
  rw [mdifferentiableWithinAt_iff_target]
  refine ⟨hc, ?_⟩
  rw [mdifferentiableWithinAt_iff_differentiableWithinAt]
  set K := (exists_chart (c t)).choose
  have hK : (c t).val ∈ K.toFlat.source := (exists_chart (c t)).choose_spec
  have hG : DifferentiableAt ℝ K.toFlat (c t).val :=
    ((contMDiffOn_iff_contDiffOn.1 K.contMDiffOn).contDiffAt
      (K.toFlat.open_source.mem_nhds hK)).differentiableAt (by simp)
  refine (hG.comp_differentiableWithinAt t h.differentiableWithinAt).congr_of_eventuallyEq ?_
    (K.chart_apply (c t) hK)
  filter_upwards [h.continuousWithinAt.eventually (K.toFlat.open_source.mem_nhds hK)] with r hr
  exact K.chart_apply (c t) hr

/-- On a set with unique derivatives the integral curves of a field are the curves moving with
it in space. -/
theorem isMIntegralCurveOn_iff {W : Space → Space} {c : ℝ → HoledShell} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) : IsMIntegralCurveOn c (vector W) s ↔
      ∀ t ∈ s, HasDerivWithinAt (fun r => (c r).val) (W (c t).val) s t := by
  refine forall₂_congr fun t ht => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (((contMDiff_val (c t)).mdifferentiableAt (by simp)).hasMFDerivAt
      ).comp_hasMFDerivWithinAt t h
    refine (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1).congr_fderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    show mvfderiv (𝓡∂ 3) val (c t) ((1 : ℝ) • vector W (c t)) = (1 : ℝ) • W (c t).val
    rw [one_smul, one_smul, mvfderiv_vector]
  · have hm := (mdifferentiableWithinAt_of_val h).hasMFDerivWithinAt
    have h1 := (((contMDiff_val (c t)).mdifferentiableAt (by simp)).hasMFDerivAt
      ).comp_hasMFDerivWithinAt t hm
    obtain ⟨L, hL, hL1⟩ : ∃ L : ℝ →L[ℝ] Space, HasFDerivWithinAt (fun r => (c r).val) L s t ∧
        L 1 = mvfderiv (𝓡∂ 3) val (c t) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 3) c s t (1 : ℝ)) :=
      ⟨_, hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1, rfl⟩
    have h2 := (hL.hasDerivWithinAt.derivWithin (hs t ht)).symm.trans (h.derivWithin (hs t ht))
    refine hm.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    show _ = (1 : ℝ) • vector W (c t)
    rw [one_smul]
    apply (bijective_mvfderiv_val (c t)).1
    rw [mvfderiv_vector]
    exact hL1.symm.trans h2

theorem carrier_ne_zero {x : Space} (hx : x ∈ carrier) : x ≠ 0 := val_ne_zero (mk x hx)

theorem exists_lipschitzOnWith (P : Twists) : ∃ K, LipschitzOnWith K (spaceField P) carrier := by
  have hK : IsCompact carrier := Shell.isCompact_carrier.of_isClosed_subset
    (isClosed_le continuous_const contDiff_gauge.continuous) fun _ hx => (mem_carrier_iff.1 hx).1
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK fun x hx => ?_
  obtain ⟨K, t, ht, hl⟩ :=
    ((contDiffAt_spaceField P (carrier_ne_zero hx)).of_le
      (show (1 : ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hl⟩

/-- Two trajectories in the holed shell that meet agree from then on. -/
theorem eq_of_eq_left (P : Twists) {f g : ℝ → Space} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (spaceField P (f t)) (Icc a b) t ∧ f t ∈ carrier)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (spaceField P (g t)) (Icc a b) t ∧ g t ∈ carrier)
    (h : f a = g a) : f b = g b := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith P
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => spaceField P) (s := fun _ => carrier)
    (fun _ _ => hK) (fun t ht => (hf t ht).1.continuousWithinAt) (fun t ht => ?_)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).2) (fun t ht => (hg t ht).1.continuousWithinAt)
    (fun t ht => ?_) (fun t ht => (hg t (Ico_subset_Icc_self ht)).2) h (right_mem_Icc.2 hab)
  · exact (hf t (Ico_subset_Icc_self ht)).1.mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  · exact (hg t (Ico_subset_Icc_self ht)).1.mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

/-- A function with positive derivative at each of its zeros has one zero at most. -/
theorem eq_of_hasDerivWithinAt_pos {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (hp : ∀ t ∈ Icc a b, g t = 0 → 0 < g' t) (ha : g a = 0) (hb : g b = 0) : a = b := by
  rcases hab.eq_or_lt with h | h
  · exact h
  exfalso
  have hc : ContinuousOn g (Icc a b) := fun t ht => (hd t ht).continuousWithinAt
  have hright : ∀ᶠ t in 𝓝[>] a, 0 < g t := by
    have h1 := ((hd a (left_mem_Icc.2 hab)).mono_of_mem_nhdsWithin
      (show Icc a b ∈ 𝓝[>] a from mem_of_superset (Ioo_mem_nhdsGT h) Ioo_subset_Icc_self))
    have h2 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 h1
    filter_upwards [h2.eventually (lt_mem_nhds (hp a (left_mem_Icc.2 hab) ha)),
      self_mem_nhdsWithin] with t ht hta
    rw [slope_def_field, ha, sub_zero, div_pos_iff] at ht
    rcases ht with ht | ht
    · exact ht.1
    · linarith [ht.2, mem_Ioi.1 hta]
  obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hright
  obtain ⟨a₁, ha₁, ha₁b⟩ : ∃ a₁, a < a₁ ∧ a₁ ≤ min δ b := exists_between (lt_min hδ h) |>.imp
    fun _ h => ⟨h.1, h.2.le⟩
  have hga₁ : 0 < g a₁ := hδ' ⟨ha₁, ha₁b.trans (min_le_left _ _)⟩
  have hab₁ : a₁ ≤ b := ha₁b.trans (min_le_right _ _)
  set Z := Icc a₁ b ∩ g ⁻¹' {0}
  have hZ : IsClosed Z := (hc.mono (Icc_subset_Icc_left ha₁.le)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_singleton
  have hne : Z.Nonempty := ⟨b, right_mem_Icc.2 hab₁, hb⟩
  obtain ⟨⟨hm1, hm2⟩, hm0⟩ := hZ.csInf_mem hne ⟨a₁, fun x hx => hx.1.1⟩
  set m := sInf Z
  have hma : a₁ < m := lt_of_le_of_ne hm1 fun h => by
    rw [mem_preimage, mem_singleton_iff, ← h] at hm0
    linarith
  have hmI : m ∈ Icc a b := ⟨ha₁.le.trans hm1, hm2⟩
  have hpos : ∀ t ∈ Ico a₁ m, 0 < g t := by
    intro t ht
    by_contra hn
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1
      (hc.mono (Icc_subset_Icc ha₁.le (ht.2.le.trans hm2))) ⟨not_lt.1 hn, hga₁.le⟩
    exact absurd (csInf_le ⟨a₁, fun x hx => hx.1.1⟩
      (show s ∈ Z from ⟨⟨hs.1, hs.2.trans (ht.2.le.trans hm2)⟩, hs0⟩))
      (not_le.2 (hs.2.trans_lt ht.2))
  have h1 := (hd m hmI).mono_of_mem_nhdsWithin (show Icc a b ∈ 𝓝[<] m from
    mem_of_superset (Ioo_mem_nhdsLT (ha₁.trans hma)) fun t ht => ⟨ht.1.le, ht.2.le.trans hm2⟩)
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1 h1
  obtain ⟨t, ht, htI⟩ := ((h2.eventually (lt_mem_nhds (hp m hmI hm0))).and
    (Ioo_mem_nhdsLT hma)).exists
  rw [slope_def_field, show g m = 0 from hm0, sub_zero, div_pos_iff] at ht
  rcases ht with ht | ht
  · linarith [ht.2, htI.2]
  · linarith [ht.1, hpos t ⟨htI.1.le, htI.2⟩]

theorem fderiv_axial_spaceField_pos (P : Twists) {p : HoledShell} (hz : axial p.val = 0) :
    0 < fderiv ℝ axial p.val (spaceField P p.val) := by
  have hx := val_ne_zero p
  rcases far_or_exists p with h | ⟨y, hy, hp, h1, hn, h2⟩
  · rw [spaceField_of_far P h]
    have hl : HasDerivAt (fun r : ℝ => p.val + r • meridian (levelSpeed P p.val) p.val)
        (meridian (levelSpeed P p.val) p.val) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (meridian (levelSpeed P p.val) p.val)).const_add p.val
    have ha := hasDerivWithinAt_dirCoord (S := levelSpeed P p.val) (t := (0 : ℝ))
      (c := fun r => p.val + r • meridian (levelSpeed P p.val) p.val) (s := univ)
      (hasDerivWithinAt_univ.2 (by simpa using hl)) (by simpa using hx) 2
    have hb := ((Shell.contDiffAt_axial hx).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    rw [(hb.unique (hasDerivWithinAt_univ.1 ha))]
    simp [show dirCoord 2 p.val = axial p.val from rfl, hz]
  · have hy0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
    have h20 : y 2 = 0 := by
      rw [← hp, axial_point hy] at hz
      linarith
    have hζ : polar y = 0 := by rw [polar, h20, zero_div]
    rw [← hp, spaceField_central P hy h1 h2]
    have hl : HasDerivAt (fun r : ℝ => y + r • centralField P y) (centralField P y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (centralField P y)).const_add y
    have hb := (((Shell.contDiffAt_axial (hp.symm ▸ hx)).differentiableAt (by simp)).hasFDerivAt.comp y
      ((contDiffAt_point hy).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq
        (0 : ℝ) hl (by simp)
    have ha : HasDerivAt (fun r : ℝ => (y + r • centralField P y) 2 / 10)
        (centralField P y 2 / 10) 0 :=
      ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        hl).div_const 10
    have hev : (axial ∘ point) ∘ (fun r : ℝ => y + r • centralField P y) =ᶠ[𝓝 0]
        fun r : ℝ => (y + r • centralField P y) 2 / 10 := by
      have hcont : Tendsto (fun r : ℝ => y + r • centralField P y) (𝓝 0) (𝓝 y) :=
        Continuous.tendsto' (by fun_prop) 0 y (by simp)
      filter_upwards [hcont.eventually (isOpen_box.mem_nhds hy)] with r hr
      exact axial_point hr
    have he := hb.unique (ha.congr_of_eventuallyEq hev)
    simp only [ContinuousLinearMap.comp_apply] at he
    rw [he]
    have : centralField P y 2 = turnSpeed y := by
      simp [centralField, hζ, h20, turnSpeed]
    rw [this]
    exact div_pos (turnSpeed_pos hy0 (by linarith [h2])) (by norm_num)

theorem hasDerivWithinAt_axial_pos (P : Twists) {c : ℝ → HoledShell} {s : Set ℝ} {t : ℝ}
    (hc : HasDerivWithinAt (fun r => (c r).val) (spaceField P (c t).val) s t)
    (hz : axial (c t).val = 0) :
    ∃ r, 0 < r ∧ HasDerivWithinAt (fun r => axial (c r).val) r s t :=
  ⟨_, fderiv_axial_spaceField_pos P hz,
    ((Shell.contDiffAt_axial (val_ne_zero (c t))).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivWithinAt t hc⟩

/-- A trajectory to the equator that at some time is on a curve of the field below it, ends at
the point of that curve on the equator. -/
theorem eq_of_meets (P : Twists) {c : ℝ → HoledShell}
    (hc : ∀ t ∈ Iic (0 : ℝ),
      HasDerivWithinAt (fun r => (c r).val) (spaceField P (c t).val) (Iic 0) t)
    (hz : axial (c 0).val = 0) {γ : ℝ → Space}
    (hγ : ∀ t ≤ (0 : ℝ), HasDerivAt γ (spaceField P (γ t)) t ∧ γ t ∈ carrier)
    (hγ0 : axial (γ 0) = 0) (hγneg : ∀ t < (0 : ℝ), axial (γ t) < 0)
    {T τ : ℝ} (hT : T ≤ 0) (hTτ : T + τ ≤ 0) (h : (c T).val = γ (T + τ)) :
    (c 0).val = γ 0 := by
  set m := min 0 (-τ) with hm
  have hTm : T ≤ m := le_min hT (by linarith)
  have hm0 : m ≤ 0 := min_le_left _ _
  have hmτ : m + τ ≤ 0 := by linarith [min_le_right (0 : ℝ) (-τ)]
  have heq : (c m).val = γ (m + τ) := by
    refine eq_of_eq_left P (f := fun t => (c t).val) (g := fun t => γ (t + τ)) hTm
      (fun t ht => ⟨(hc t (ht.2.trans hm0)).mono fun r hr => hr.2.trans hm0, val_mem _⟩)
      (fun t ht => ?_) h
    obtain ⟨h1, h2⟩ := hγ (t + τ) (by linarith [ht.2])
    exact ⟨(h1.comp_add_const t τ).hasDerivWithinAt, h2⟩
  rcases lt_trichotomy τ 0 with hτ | hτ | hτ
  · rw [show m = 0 from min_eq_left (by linarith)] at heq
    have := hγneg τ hτ
    rw [zero_add] at heq
    rw [← heq, hz] at this
    exact absurd this (lt_irrefl 0)
  · rw [show m = 0 by rw [hm, hτ, neg_zero, min_self], hτ, add_zero] at heq
    exact heq
  · have hmτ' : m = -τ := min_eq_right (by linarith)
    rw [hmτ', neg_add_cancel] at heq
    choose! r hr hrd using fun t (ht : t ∈ Icc (-τ) 0 ∧ axial (c t).val = 0) =>
      hasDerivWithinAt_axial_pos P ((hc t ht.1.2).mono (Icc_subset_Iic_self (a := -τ))) ht.2
    have hdiff : ∀ t ∈ Icc (-τ) 0, HasDerivWithinAt (fun r => axial (c r).val)
        (derivWithin (fun r => axial (c r).val) (Icc (-τ) 0) t) (Icc (-τ) 0) t := fun t ht =>
      ((((Shell.contDiffAt_axial (val_ne_zero (c t))).differentiableAt (by simp)).hasFDerivAt
        |>.comp_hasDerivWithinAt t ((hc t ht.2).mono Icc_subset_Iic_self))
        ).differentiableWithinAt.hasDerivWithinAt
    have := eq_of_hasDerivWithinAt_pos (by linarith : -τ ≤ 0) hdiff (fun t ht h0 => ?_)
      (by rw [show axial (c (-τ)).val = axial (γ 0) from congrArg axial heq, hγ0]) hz
    · linarith
    · rw [(hrd t ⟨ht, h0⟩).derivWithin (uniqueDiffOn_Icc (by linarith) t ht)]
      exact hr t ⟨ht, h0⟩

/-- A quantity decaying at rate one that has limit zero backwards is zero. -/
theorem eq_zero_of_decay {f : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t ∈ Iic T, HasDerivWithinAt f (-f t) (Iic T) t) (hl : Tendsto f atBot (𝓝 0)) :
    f T = 0 := by
  have hd : ∀ t ∈ Iic T, HasDerivWithinAt (fun t => f t * Real.exp t) 0 (Iic T) t := fun t ht =>
    ((hf t ht).mul (Real.hasDerivAt_exp t).hasDerivWithinAt).congr_deriv (by ring)
  have hconst : ∀ t ≤ T, f t * Real.exp t = f T * Real.exp T := fun t ht => by
    have h1 := Shell.le_of_hasDerivWithinAt_Iic hd (fun _ _ => le_rfl) ht
    have h2 := Shell.le_of_hasDerivWithinAt_Iic (f := fun r => -(f r * Real.exp r))
      (f' := fun _ => 0) (fun r hr => (hd r hr).neg.congr_deriv (by simp)) (fun _ _ => le_rfl) ht
    linarith
  have hlim : Tendsto (fun _ : ℝ => f T * Real.exp T) atBot (𝓝 0) := by
    have h := hl.mul Real.tendsto_exp_atBot
    rw [mul_zero] at h
    exact h.congr' ((eventually_le_atBot T).mono hconst)
  exact (mul_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds hlim)).resolve_right
    (Real.exp_pos T).ne'

/-! ### The directions along the trajectories -/

/-- The direction at time `t` on the meridian of longitude `u`. -/
def ascDir (u : Circle) (t : ℝ) : Space :=
  !₂[(u : ℂ).re / Real.cosh t, (u : ℂ).im / Real.cosh t, Real.tanh t]

theorem norm_ascDir (u : Circle) (t : ℝ) : ‖ascDir u t‖ = 1 := by
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe]; ring
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  simp [ascDir, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos t).ne']
  linear_combination hu + Real.cosh_sq_sub_sinh_sq t * (-1)

theorem hasDerivAt_ascDir (u : Circle) (t : ℝ) :
    HasDerivAt (ascDir u) (EuclideanSpace.single 2 1 - Real.tanh t • ascDir u t) t := by
  have hc := Real.cosh_pos t
  have hsech : HasDerivAt (fun r => (Real.cosh r)⁻¹) (-(Real.tanh t * (Real.cosh t)⁻¹)) t := by
    refine ((Real.hasDerivAt_cosh t).inv hc.ne').congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  refine Sutured.Test.hasDerivAt_euclidean fun i => ?_
  fin_cases i
  · refine (hsech.const_mul (u : ℂ).re).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    · simp [ascDir, div_eq_mul_inv]; ring
    · simp [ascDir, div_eq_mul_inv]
  · refine (hsech.const_mul (u : ℂ).im).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    · simp [ascDir, div_eq_mul_inv]; ring
    · simp [ascDir, div_eq_mul_inv]
  · refine (Shell.hasDerivAt_tanh t).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    · simp [ascDir]; ring
    · simp [ascDir]

theorem sech_eq_sqrt (t : ℝ) : Real.sqrt (1 - Real.tanh t ^ 2) = (Real.cosh t)⁻¹ ∧
    1 - Real.tanh t ^ 2 = (Real.cosh t)⁻¹ ^ 2 := by
  have h : 1 - Real.tanh t ^ 2 = (Real.cosh t)⁻¹ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos t).ne']
    linear_combination Real.cosh_sq_sub_sinh_sq t
  exact ⟨by rw [h, Real.sqrt_sq (inv_pos.2 (Real.cosh_pos t)).le], h⟩

theorem tendsto_ascDir (u : Circle) : Tendsto (ascDir u) atBot (𝓝 !₂[0, 0, -1]) := by
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
  fin_cases i
  · simpa [div_eq_mul_inv] using Shell.tendsto_inv_cosh_atBot.const_mul (u : ℂ).re
  · simpa [div_eq_mul_inv] using Shell.tendsto_inv_cosh_atBot.const_mul (u : ℂ).im
  · simpa using Shell.tendsto_tanh_atBot

theorem tanh_neg_of_neg {t : ℝ} (ht : t < 0) : Real.tanh t < 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_neg_of_neg_of_pos (Real.sinh_neg_iff.2 ht) (Real.cosh_pos t)

/-- Directions below the equator, off the pole, are reached on the meridians. -/
theorem exists_ascDir_eq {d : Space} (hd : ‖d‖ = 1) (h1 : -1 < d 2) (h2 : d 2 < 0) :
    ∃ u τ, τ < 0 ∧ ascDir u τ = d := by
  set τ := Real.artanh (d 2)
  have ht : Real.tanh τ = d 2 := Real.tanh_artanh ⟨h1, by linarith⟩
  have hτ : τ < 0 := Real.artanh_neg ⟨h1, h2⟩
  have hc := Real.cosh_pos τ
  have hsum : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) d
    simp [Fin.sum_univ_three, hd, sq_abs] at this
    linarith
  have hsech := (sech_eq_sqrt τ).2
  rw [ht] at hsech
  let w : ℂ := ⟨d 0 * Real.cosh τ, d 1 * Real.cosh τ⟩
  have hw : w ∈ Submonoid.unitSphere ℂ := by
    simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm, w]
    have : (d 0 * Real.cosh τ) ^ 2 + (d 1 * Real.cosh τ) ^ 2 = 1 := by
      rw [mul_pow, mul_pow, ← add_mul, show d 0 ^ 2 + d 1 ^ 2 = 1 - d 2 ^ 2 by linarith, hsech,
        ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow]
    rw [Complex.norm_eq_sqrt_sq_add_sq, this, Real.sqrt_one]
  refine ⟨⟨w, hw⟩, τ, hτ, ?_⟩
  ext i
  fin_cases i
  · simp [ascDir, w]; field_simp
  · simp [ascDir, w]; field_simp
  · simpa [ascDir] using ht

theorem hasDerivAt_oneAddTurn (t : ℝ) : HasDerivAt (fun r => 1 + flatTurn (Real.tanh r))
    (deriv flatTurn (Real.tanh t) * (1 - Real.tanh t ^ 2)) t :=
  ((contDiff_flatTurn.differentiable (by simp) _).hasDerivAt.comp t
    (Shell.hasDerivAt_tanh t)).const_add 1

theorem oneAddTurn_facts {t : ℝ} (ht : t ≤ 0) :
    0 ≤ 1 + flatTurn (Real.tanh t) ∧ 1 + flatTurn (Real.tanh t) ≤ 1 ∧
      (Real.tanh t < -edge → 1 + flatTurn (Real.tanh t) = 0) ∧
      ((1 + flatTurn (Real.tanh t)) * push (Real.tanh t) = 0) ∧
      (t ≤ -2 → 1 + flatTurn (Real.tanh t) = 0) := by
  have h0 := Shell.tanh_nonpos ht
  have h1 := abs_le.1 (abs_flatTurn_le (Real.tanh t))
  have hle : flatTurn (Real.tanh t) ≤ 0 := by
    rw [flatTurn, Real.smoothTransition.zero_of_nonpos (by linarith)]
    linarith [Real.smoothTransition.nonneg (-(4 * Real.tanh t) - 1)]
  have hzero : Real.tanh t < -edge → 1 + flatTurn (Real.tanh t) = 0 := fun h => by
    rw [flatTurn_of_le_neg_half (by linarith [Shell.half_lt_edge])]; norm_num
  refine ⟨by linarith, by linarith, hzero, ?_, fun h => ?_⟩
  · rcases lt_or_ge (Real.tanh t) (-edge) with h | h
    · rw [hzero h, zero_mul]
    · rw [Shell.push_of_abs_le (abs_le.2 ⟨h, h0.trans Shell.edge_pos.le⟩), mul_zero]
  · rw [flatTurn_of_le_neg_half (by linarith [Shell.half_lt_edge, Shell.tanh_le_neg_edge h])]
    norm_num

/-! ### Out of the south pole of the middle sphere -/

/-- The global circle stays off the ball of radius two of the chart. -/
def IsClear (T : Twist) : Prop :=
  ∀ u : Circle, 1 / 2 ≤ ‖graphCircle T.slope T.const u - 1‖

/-- The level on the trajectory of longitude `u`. -/
def outerLevel (T : Twist) (u : Circle) (t : ℝ) : ℝ :=
  Real.tanh ((T.slope * (u : ℂ).re + T.const) * (1 + flatTurn (Real.tanh t)))

/-- The trajectory out of the south pole of the middle sphere of longitude `u`. -/
def outerAsc (T : Twist) (u : Circle) (t : ℝ) : Space :=
  Real.sqrt (2 + outerLevel T u t) • ascDir u t

theorem abs_outerLevel_lt_one (T : Twist) (u : Circle) (t : ℝ) : |outerLevel T u t| < 1 :=
  abs_lt.2 ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

theorem outerAsc_facts (T : Twist) (u : Circle) (t : ℝ) :
    ‖outerAsc T u t‖ = Real.sqrt (2 + outerLevel T u t) ∧
      level (outerAsc T u t) = outerLevel T u t ∧
      ∀ i, dirCoord i (outerAsc T u t) = ascDir u t i := by
  have h2 : 0 < 2 + outerLevel T u t := by
    linarith [(abs_lt.1 (abs_outerLevel_lt_one T u t)).1]
  have hn : ‖outerAsc T u t‖ = Real.sqrt (2 + outerLevel T u t) := by
    rw [outerAsc, norm_smul, norm_ascDir, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨hn, by rw [level, hn, Real.sq_sqrt h2.le]; ring, fun i => ?_⟩
  rw [dirCoord, hn, outerAsc, PiLp.smul_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.2 h2).ne']

theorem axial_outerAsc (T : Twist) (u : Circle) (t : ℝ) :
    axial (outerAsc T u t) = Real.tanh t :=
  ((outerAsc_facts T u t).2.2 2).trans rfl

theorem planeProj_outerAsc (T : Twist) (u : Circle) {t : ℝ} (h : flatTurn (Real.tanh t) = 0) :
    planeProj (outerAsc T u t) = graphCircle T.slope T.const u := by
  obtain ⟨hn, hl, hd⟩ := outerAsc_facts T u t
  set A := T.slope * (u : ℂ).re + T.const
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe]; ring
  have hL : outerLevel T u t = Real.tanh A := by rw [outerLevel, h, add_zero, mul_one]
  have hc := Real.cosh_pos t
  have hR : 0 < Real.sqrt (2 + Real.tanh A) :=
    Real.sqrt_pos.2 (by linarith [Real.neg_one_lt_tanh A])
  have e0 : outerAsc T u t 0 = Real.sqrt (2 + Real.tanh A) * ((u : ℂ).re / Real.cosh t) := by
    simp [outerAsc, hL, ascDir]
  have e1 : outerAsc T u t 1 = Real.sqrt (2 + Real.tanh A) * ((u : ℂ).im / Real.cosh t) := by
    simp [outerAsc, hL, ascDir]
  have hratio : (1 + Real.tanh A) / (1 - Real.tanh A) = Real.exp A ^ 2 := by
    have hn : Real.exp A * Real.exp (-A) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have := Real.exp_pos A
    have := Real.exp_pos (-A)
    rw [Real.tanh_eq, div_eq_iff (by
      rw [ne_eq, sub_eq_zero, eq_comm, div_eq_one_iff_eq (by positivity)]
      intro h; linarith)]
    field_simp
    linear_combination (-2 * Real.exp A) * hn
  set R := Real.sqrt (2 + Real.tanh A)
  have hroot : Real.sqrt ((1 + Real.tanh A) / (1 - Real.tanh A) /
      ((R * ((u : ℂ).re / Real.cosh t)) ^ 2 + (R * ((u : ℂ).im / Real.cosh t)) ^ 2)) =
      Real.exp A * Real.cosh t / R := by
    rw [← Real.sqrt_sq (div_nonneg (mul_nonneg (Real.exp_pos A).le hc.le) hR.le)]
    congr 1
    rw [hratio, mul_pow, mul_pow, div_pow, div_pow, ← mul_add, ← add_div, hu]
    field_simp
  rw [planeProj, hl, hL, e0, e1, hroot, graphCircle]
  apply Complex.ext
  · simp [A]; field_simp
  · simp [A]; field_simp

theorem outerAsc_far {T : Twist} (hT : IsClear T) (u : Circle) {t : ℝ} (ht : t ≤ 0) :
    outerAsc T u t ∈ domain → 19 / 10 ≤ ‖coord (outerAsc T u t)‖ := fun _ => by
  have h0 := Shell.tanh_nonpos ht
  rcases le_or_gt (Real.tanh t) (-(1 / 5)) with h | h
  · have h2 : |coord (outerAsc T u t) 2| ≤ ‖coord (outerAsc T u t)‖ :=
      PiLp.norm_apply_le (coord (outerAsc T u t)) 2
    rw [show coord (outerAsc T u t) 2 = 10 * axial (outerAsc T u t) by simp [coord],
      axial_outerAsc, abs_of_nonpos (by linarith)] at h2
    linarith
  · have hw := planeProj_outerAsc T u
      (flatTurn_of_abs_le (by rw [abs_of_nonpos h0]; linarith))
    set y := coord (outerAsc T u t)
    have hy : 4 * ‖graphCircle T.slope T.const u - 1‖ ≤ ‖y‖ := by
      rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three, mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Real.norm_eq_abs, sq_abs]
      simp [y, coord, hw]
      nlinarith [sq_nonneg (10 * axial (outerAsc T u t))]
    linarith [hT u]

theorem hasDerivAt_outerAsc (P : Twists) (hT : IsClear P.lower) (u : Circle) {t : ℝ} (ht : t ≤ 0) :
    HasDerivAt (outerAsc P.lower u) (spaceField P (outerAsc P.lower u t)) t := by
  obtain ⟨hn, hl, hd⟩ := outerAsc_facts P.lower u t
  obtain ⟨-, -, -, hpush, -⟩ := oneAddTurn_facts ht
  rw [spaceField_of_far P (outerAsc_far hT u ht)]
  set T := P.lower
  set A := T.slope * (u : ℂ).re + T.const
  set L := outerLevel T u t
  have hax := axial_outerAsc T u t
  have h0 := Shell.tanh_nonpos ht
  have hS : levelSpeed P (outerAsc T u t) =
      (1 - L ^ 2) * (A * (deriv flatTurn (Real.tanh t) * (1 - Real.tanh t ^ 2))) := by
    have hpush' : L * push (Real.tanh t) = 0 := by
      rcases mul_eq_zero.1 hpush with h | h
      · simp [L, outerLevel, h]
      · rw [h, mul_zero]
    have hat : twistTerm (P.at (Real.tanh t)) (outerAsc T u t) =
        twistTerm T (outerAsc T u t) := by
      rcases h0.lt_or_eq with h | h
      · rw [Twists.at, if_pos h]
      · rw [twistTerm_eq_zero (Or.inl (by rw [hax, h]; norm_num)),
          twistTerm_eq_zero (Or.inl (by rw [hax, h]; norm_num))]
    rw [levelSpeed, hl, hax, hpush', hat, twistTerm, hax, hd 0, flatSideTwist,
      (sech_eq_sqrt t).1, (sech_eq_sqrt t).2]
    simp [ascDir, A]
    left
    ring
  have hpos : 0 < 2 + L := by
    linarith [(abs_lt.1 (abs_outerLevel_lt_one T u t)).1]
  have hR : HasDerivAt (fun r => Real.sqrt (2 + outerLevel T u r))
      (levelSpeed P (outerAsc T u t) / (2 * Real.sqrt (2 + L))) t := by
    refine (((Shell.hasDerivAt_tanh _).comp t ((hasDerivAt_oneAddTurn t).const_mul A)).const_add 2
      |>.sqrt hpos.ne').congr_deriv ?_
    rw [hS]
    rfl
  refine (hR.smul (hasDerivAt_ascDir u t)).congr_deriv ?_
  have hsq : Real.sqrt (2 + L) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [meridian, hn, hax]
  rw [outerAsc]
  generalize levelSpeed P (outerAsc T u t) = S
  generalize Real.sqrt (2 + L) = R at hsq ⊢
  match_scalars <;> field_simp
  ring

theorem outerAsc_mem {T : Twist} (hT : IsClear T) (u : Circle) {t : ℝ} (ht : t ≤ 0) :
    outerAsc T u t ∈ carrier := by
  have hl := (outerAsc_facts T u t).2.1
  refine mem_carrier_iff.2 ⟨?_, (margin_of_far fun h => by linarith [outerAsc_far hT u ht h]).le⟩
  show 0 ≤ Shell.gauge _
  rw [Shell.gauge, hl]
  linarith [(sq_lt_one_iff_abs_lt_one _).2 (abs_outerLevel_lt_one T u t)]

theorem equatorPoint_eq_smul (z : ℂ) :
    equatorPoint z = Shell.stretch (Complex.normSq z) • (!₂[z.re, z.im, 0] : Space) := by
  rw [equatorPoint, Shell.flat_apply]

theorem outerAsc_zero (T : Twist) (u : Circle) :
    outerAsc T u 0 = equatorPoint (graphCircle T.slope T.const u) := by
  set A := T.slope * (u : ℂ).re + T.const
  have hQ : Complex.normSq (graphCircle T.slope T.const u) = Real.exp A ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, Shell.norm_graphCircle]
  have hpos : 0 < Real.exp A ^ 2 := pow_pos (Real.exp_pos A) 2
  have hrad : Real.sqrt (2 + Real.tanh A) = Shell.stretch (Real.exp A ^ 2) * Real.exp A := by
    rw [← Real.sqrt_sq (mul_pos (Shell.stretch_pos hpos) (Real.exp_pos A)).le]
    congr 1
    rw [mul_pow, Shell.stretch_sq hpos, Real.tanh_eq]
    have hn : Real.exp A * Real.exp (-A) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have := Real.exp_pos A
    have := Real.exp_pos (-A)
    field_simp
    linear_combination (-2 * Real.exp A) * hn
  rw [equatorPoint_eq_smul, hQ, outerAsc, outerLevel, Real.tanh_zero,
    flatTurn_of_abs_le (by norm_num), add_zero, mul_one, hrad]
  ext i
  fin_cases i <;> simp [ascDir, graphCircle, A, -Complex.ofReal_exp] <;> ring

theorem tendsto_outerAsc (T : Twist) (u : Circle) :
    Tendsto (outerAsc T u) atBot (𝓝 (outerPole (-1) (by norm_num)).val) := by
  have hA : Tendsto (fun t => Real.sqrt (2 + outerLevel T u t)) atBot (𝓝 (Real.sqrt 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (-2 : ℝ)] with r hr
    rw [outerLevel, (oneAddTurn_facts (show r ≤ 0 by linarith)).2.2.2.2 hr, mul_zero,
      Real.tanh_zero, add_zero]
  have he : (outerPole (-1) (by norm_num)).val = Real.sqrt 2 • (!₂[0, 0, -1] : Space) := by
    ext i
    fin_cases i <;> simp [outerPole, Shell.polePoint]
  rw [he]
  exact hA.smul (tendsto_ascDir u)

/-! ### Out of the south pole of the sphere about the centre of the chart -/

/-- The logarithm of the distance from the centre on the trajectory of longitude `u`. -/
def innerLog (T : Twist) (u : Circle) (t : ℝ) : ℝ :=
  T.small * (u : ℂ).re * (1 + flatTurn (Real.tanh t))

/-- The coordinates of the trajectory out of the inner south pole of longitude `u`. -/
def innerPath (T : Twist) (u : Circle) (t : ℝ) : Space :=
  Real.exp (innerLog T u t) • ascDir u t

/-- The trajectory out of the inner south pole. -/
def innerAsc (T : Twist) (u : Circle) (t : ℝ) : Space := point (innerPath T u t)

theorem innerPath_facts {T : Twist} (hT : |T.small| ≤ 3 / 10) (u : Circle) {t : ℝ} (ht : t ≤ 0) :
    ‖innerPath T u t‖ = Real.exp (innerLog T u t) ∧ |innerLog T u t| ≤ 3 / 10 ∧
      polar (innerPath T u t) = Real.tanh t ∧ lateral (innerPath T u t) =
        (u : ℂ).re / Real.cosh t ∧
      innerPath T u t ∈ box ∧ 1 / 2 ≤ ‖innerPath T u t‖ ∧ ‖innerPath T u t‖ ≤ 8 / 5 := by
  have he := Real.exp_pos (innerLog T u t)
  have hn : ‖innerPath T u t‖ = Real.exp (innerLog T u t) := by
    rw [innerPath, norm_smul, norm_ascDir, mul_one, Real.norm_of_nonneg he.le]
  obtain ⟨hk0, hk1, -⟩ := oneAddTurn_facts ht
  have hre : |(u : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe u)
  have hl : |innerLog T u t| ≤ 3 / 10 := by
    rw [innerLog, abs_mul, abs_mul, abs_of_nonneg hk0]
    calc |T.small| * |(u : ℂ).re| * (1 + flatTurn (Real.tanh t)) ≤ 3 / 10 * 1 * 1 :=
          mul_le_mul (mul_le_mul hT hre (abs_nonneg _) (by norm_num)) hk1 hk0 (by norm_num)
      _ = 3 / 10 := by norm_num
  have hlo : 1 / 2 ≤ ‖innerPath T u t‖ := by
    rw [hn]
    have := Real.add_one_le_exp (innerLog T u t)
    linarith [(abs_le.1 hl).1]
  have hhi : ‖innerPath T u t‖ ≤ 8 / 5 := by
    rw [hn]
    have h1 := Real.exp_le_exp.2 (abs_le.1 hl).2
    have h2 := Real.exp_bound' (x := (3 / 10 : ℝ)) (by norm_num) (by norm_num) (n := 4)
      (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2
    linarith
  refine ⟨hn, hl, ?_, ?_, closedBall_subset_box (mem_closedBall_zero_iff.2 (by linarith)), hlo, hhi⟩
  · rw [polar, hn, innerPath, PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ he.ne']
    simp [ascDir]
  · rw [lateral, hn, innerPath, PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ he.ne']
    simp [ascDir]

theorem hasDerivAt_innerAsc (P : Twists) (hT : |P.lower.small| ≤ 3 / 10) (u : Circle) {t : ℝ}
    (ht : t ≤ 0) : HasDerivAt (innerAsc P.lower u) (spaceField P (innerAsc P.lower u t)) t := by
  obtain ⟨hn, hl, hpol, hlat, hb, hlo, hhi⟩ := innerPath_facts hT u ht
  obtain ⟨-, -, -, hpush, -⟩ := oneAddTurn_facts ht
  set T := P.lower
  set y := innerPath T u t
  have h2 : |y 2| < 5 / 2 := (PiLp.norm_apply_le y 2).trans_lt (by linarith)
  rw [innerAsc, spaceField_central P hb hlo h2]
  refine ((contDiffAt_point hb).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t ?_
  set d := T.small * (u : ℂ).re * (deriv flatTurn (Real.tanh t) * (1 - Real.tanh t ^ 2))
  have hrad : radialSpeed P y = ‖y‖ * d := by
    have hat : smallTwist (P.at (Real.tanh t)) y = smallTwist T y := by
      rcases (Shell.tanh_nonpos ht).lt_or_eq with h | h
      · rw [Twists.at, if_pos h]
      · simp [smallTwist, hpol, h, flatSideTwist_of_abs_lt]
    have hzero : innerLog T u t * push (Real.tanh t) = 0 := by
      rw [innerLog, mul_assoc, hpush, mul_zero]
    rw [radialSpeed, blend_of_le hhi, logSpeed, hn, Real.log_exp, hpol, hzero,
      twistBump_of_abs_le hl, hat, smallTwist, hlat, hpol, flatSideTwist, (sech_eq_sqrt t).1]
    simp only [d, (sech_eq_sqrt t).2]
    ring
  have hturn : turnSpeed y = ‖y‖ := by rw [turnSpeed, blend_of_le hhi]; ring
  refine (((hasDerivAt_oneAddTurn t).const_mul (T.small * (u : ℂ).re)).exp.smul
    (hasDerivAt_ascDir u t)).congr_deriv ?_
  show _ = centralField P y
  rw [centralField, hturn, hrad, hpol, hn]
  show Real.exp (innerLog T u t) • (EuclideanSpace.single 2 1 - Real.tanh t • ascDir u t) +
    (Real.exp (innerLog T u t) * d) • ascDir u t = _
  simp only [y, innerPath, smul_smul]
  match_scalars
  all_goals field_simp [(Real.exp_pos (innerLog T u t)).ne']

theorem innerAsc_mem {T : Twist} (hT : |T.small| ≤ 3 / 10) (u : Circle) {t : ℝ} (ht : t ≤ 0) :
    innerAsc T u t ∈ carrier :=
  point_mem_carrier (innerPath_facts hT u ht).2.2.2.2.1 (innerPath_facts hT u ht).2.2.2.2.2.1

theorem axial_innerAsc {T : Twist} (hT : |T.small| ≤ 3 / 10) (u : Circle) {t : ℝ} (ht : t ≤ 0) :
    axial (innerAsc T u t) = Real.exp (innerLog T u t) * Real.tanh t / 10 := by
  rw [innerAsc, axial_point (innerPath_facts hT u ht).2.2.2.2.1]
  simp [innerPath, ascDir]

theorem innerAsc_zero (T : Twist) (u : Circle) :
    innerAsc T u 0 = equatorPoint (1 + (1 / 4 : ℝ) • graphCircle T.small 0 u) := by
  have h2 : innerPath T u 0 2 = 0 := by simp [innerPath, ascDir]
  have hp : planeOf (innerPath T u 0) = 1 + (1 / 4 : ℝ) • graphCircle T.small 0 u := by
    apply Complex.ext <;>
      simp [planeOf, innerPath, ascDir, innerLog, flatTurn_of_abs_le, graphCircle,
        -Complex.ofReal_exp] <;> ring
  rw [innerAsc, point, h2, hp]
  simp

theorem tendsto_innerAsc (T : Twist) (u : Circle) :
    Tendsto (innerAsc T u) atBot (𝓝 (innerPole (-1) (by norm_num)).val) := by
  have hb := single_mem_box (show (-1 : ℝ) ^ 2 = 1 by norm_num)
  have hA : Tendsto (fun t => Real.exp (innerLog T u t)) atBot (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (-2 : ℝ)] with r hr
    rw [innerLog, (oneAddTurn_facts (show r ≤ 0 by linarith)).2.2.2.2 hr, mul_zero, Real.exp_zero]
  have h := hA.smul (tendsto_ascDir u)
  rw [one_smul, show (!₂[0, 0, -1] : Space) = EuclideanSpace.single 2 (-1) by
    ext i; fin_cases i <;> simp] at h
  exact (contDiffAt_point hb).continuousAt.tendsto.comp h

/-! ### The ascending discs -/

/-- The circles in which the twist `T` cuts the plane: around the axis and around the hole. -/
def circleMap (T : Twist) : Fin 2 → Circle → ℂ :=
  ![graphCircle T.slope T.const, fun u => 1 + (1 / 4 : ℝ) • graphCircle T.small 0 u]

/-- The twist is small enough for its circles to be those of the discs. -/
def IsAdapted (T : Twist) : Prop := IsClear T ∧ |T.small| ≤ 3 / 10

theorem eq_pole_of_eq (P : Twists) {c : ℝ → HoledShell}
    (hc : ∀ t ∈ Iic (0 : ℝ),
      HasDerivWithinAt (fun r => (c r).val) (spaceField P (c t).val) (Iic 0) t)
    {p : HoledShell} (hp : field P p = 0) {T : ℝ} (hT : T ≤ 0) (h : c T = p) : c 0 = p := by
  refine ext (eq_of_eq_left P (f := fun t => (c t).val) (g := fun _ => p.val) hT
    (fun t ht => ⟨(hc t ht.2).mono Icc_subset_Iic_self, val_mem _⟩)
    (fun t _ => ⟨?_, val_mem _⟩) (congrArg val h))
  rw [(field_eq_zero_iff_space P p).1 hp]
  exact hasDerivWithinAt_const _ _ _

theorem eq_of_tendsto_outerPole (P : Twists) (hP : IsAdapted P.lower) {c : ℝ → HoledShell}
    (hc : IsMIntegralCurveOn c (field P) (Iic 0)) (hz : axial (c 0).val = 0)
    (hlim : Tendsto c atBot (𝓝 (outerPole (-1) (by norm_num)))) :
    ∃ u, (c 0).val = equatorPoint (circleMap P.lower 0 u) := by
  have hC := (isMIntegralCurveOn_iff (uniqueDiffOn_Iic (0 : ℝ))).1 hc
  have hσ : (-1 : ℝ) ^ 2 = 1 := by norm_num
  obtain ⟨T, hT⟩ := eventually_atBot.1 ((((continuous_val.tendsto _).comp hlim).eventually
    ((outerChart (-1)).open_source.mem_nhds
      (Shell.polePoint_mem_poleSource hσ))).and (eventually_le_atBot (0 : ℝ)))
  have hT0 : T ≤ 0 := (hT T le_rfl).2
  have hsrc : ∀ t ≤ T, (c t).val ∈ Shell.poleSource (-1) := fun t ht => (hT t ht).1
  have hz' : ∀ t ≤ T, axial (c t).val < -(9 / 10) := fun t ht => by
    linarith [Shell.lt_mul_axial (hsrc t ht)]
  have hlev : level (c T).val = 0 := by
    refine eq_zero_of_decay (f := fun t => level (c t).val) (fun t ht => ?_) ?_
    · have h := hC t (mem_Iic.2 ((mem_Iic.1 ht).trans hT0))
      have hz1 := hz' t ht
      rw [spaceField_of_axial P (by rw [abs_of_neg (by linarith)]; linarith)] at h
      refine ((hasDerivWithinAt_level h (val_ne_zero _)).mono
        (Iic_subset_Iic.2 hT0)).congr_deriv ?_
      rw [levelSpeed, twistTerm_eq_zero (Or.inr (by rw [abs_of_neg (by linarith)]; linarith)),
        Shell.push_of_le_neg (by linarith)]
      ring
    · have h := ((Shell.contDiff_level.continuous.comp continuous_val).tendsto _).comp hlim
      simpa [Function.comp_def, outerPole, Shell.level_polePoint hσ] using h
  have hx := val_ne_zero (c T)
  have hn : ‖(c T).val‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    congr 1
    rw [level] at hlev
    linarith
  set d := ‖(c T).val‖⁻¹ • (c T).val
  have hd : ‖d‖ = 1 := norm_inv_smul hx
  have hd2 : d 2 = axial (c T).val := by simp [d, axial, dirCoord, div_eq_inv_mul]
  have hgt : -1 < d 2 := by
    rw [hd2]
    by_contra hle
    have h1 : axial (c T).val ^ 2 = 1 :=
      le_antisymm (Shell.axial_sq_le_one hx) (by nlinarith [not_lt.1 hle])
    have hp : field P (c T) = 0 := (field_eq_zero_iff P _).2 (Or.inl ⟨hlev, h1⟩)
    rw [eq_pole_of_eq P hC hp hT0 rfl] at hz
    linarith [hz' T le_rfl]
  obtain ⟨u, τ, hτ, hu⟩ := exists_ascDir_eq hd hgt (by rw [hd2]; linarith [hz' T le_rfl])
  have hcT : (c T).val = outerAsc P.lower u τ := by
    have h2 : Real.tanh τ < -edge := by
      have e : ascDir u τ 2 = Real.tanh τ := by simp [ascDir]
      rw [← e, hu, hd2]
      linarith [hz' T le_rfl, Shell.edge_lt]
    rw [outerAsc, outerLevel, (oneAddTurn_facts hτ.le).2.2.1 h2, mul_zero, Real.tanh_zero,
      add_zero, hu, ← hn]
    exact (smul_inv_smul₀ (norm_ne_zero_iff.2 hx) _).symm
  refine ⟨u, ?_⟩
  show _ = equatorPoint (graphCircle P.lower.slope P.lower.const u)
  rw [← outerAsc_zero]
  refine eq_of_meets P hC hz (γ := outerAsc P.lower u) (fun t ht =>
    ⟨hasDerivAt_outerAsc P hP.1 u ht, outerAsc_mem hP.1 u ht⟩)
    (by rw [axial_outerAsc, Real.tanh_zero]) (fun t ht => ?_) hT0 (T := T) (τ := τ - T)
    (by linarith) (by rw [hcT, add_sub_cancel])
  rw [axial_outerAsc]
  exact tanh_neg_of_neg ht

theorem eq_of_tendsto_innerPole (P : Twists) (hP : IsAdapted P.lower) {c : ℝ → HoledShell}
    (hc : IsMIntegralCurveOn c (field P) (Iic 0)) (hz : axial (c 0).val = 0)
    (hlim : Tendsto c atBot (𝓝 (innerPole (-1) (by norm_num)))) :
    ∃ u, (c 0).val = equatorPoint (circleMap P.lower 1 u) := by
  have hC := (isMIntegralCurveOn_iff (uniqueDiffOn_Iic (0 : ℝ))).1 hc
  have hσ : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hb := single_mem_box hσ
  have hmem : (innerPole (-1) hσ).val ∈ (innerChart (-1)).source := by
    refine ⟨⟨point_mem hb, ?_⟩, ?_⟩
    · show coord (point _) ∈ collarBox
      rw [coord_point hb]
      exact ⟨norm_pos_iff.1 (by rw [norm_single_sign hσ]; norm_num),
        by rw [norm_single_sign hσ, Real.log_one]; norm_num⟩
    · show logStretch (coord (point _)) ∈ Shell.poleSource (-1)
      rw [coord_point hb, logStretch, norm_single_sign hσ, Real.log_one]
      convert Shell.polePoint_mem_poleSource hσ using 1
      ext i
      fin_cases i <;> simp [Shell.polePoint, mul_comm]
  obtain ⟨T, hT⟩ := eventually_atBot.1 ((((continuous_val.tendsto _).comp hlim).eventually
    ((innerChart (-1)).open_source.mem_nhds hmem)).and (eventually_le_atBot (0 : ℝ)))
  have hT0 : T ≤ 0 := (hT T le_rfl).2
  set y := fun t => coord (c t).val
  have hfacts : ∀ t ≤ T, y t ∈ box ∧ point (y t) = (c t).val ∧ polar (y t) < -(9 / 10) ∧
      |Real.log ‖y t‖| < 1 / 4 ∧ y t ≠ 0 := fun t ht => by
    obtain ⟨hdom, hcol, hpole⟩ := innerChart_source (hT t ht).1
    refine ⟨coord_mem hdom, point_coord hdom, ?_, hcol.2, hcol.1⟩
    have h := Shell.lt_mul_axial hpole
    rw [show axial (logStretch (coord ((val ∘ c) t))) = polar (y t) from
      (logStretch_facts hcol).2.2 2] at h
    linarith
  have hnorm : ∀ t ≤ T, 1 / 2 < ‖y t‖ ∧ ‖y t‖ < 8 / 5 := fun t ht => by
    obtain ⟨-, -, -, hlog, hne⟩ := hfacts t ht
    have hpos := norm_pos_iff.2 hne
    constructor
    · have h := (Real.le_log_iff_exp_le hpos).1 (abs_lt.1 hlog).1.le
      linarith [Real.add_one_le_exp (-(1 / 4) : ℝ)]
    · have h := (Real.log_lt_iff_lt_exp hpos).1 (abs_lt.1 hlog).2
      have := Real.exp_bound' (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (n := 4)
        (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
  have hlog : Real.log ‖y T‖ = 0 := by
    refine eq_zero_of_decay (f := fun t => Real.log ‖y t‖) (fun t ht => ?_) ?_
    · obtain ⟨hyb, hyp, hpol, -, hne⟩ := hfacts t ht
      have h := (hC t (mem_Iic.2 ((mem_Iic.1 ht).trans hT0))).mono (Iic_subset_Iic.2 hT0)
      have h2 : |y t 2| < 5 / 2 :=
        (PiLp.norm_apply_le (y t) 2).trans_lt (by linarith [(hnorm t ht).2])
      rw [← hyp, spaceField_central P hyb (hnorm t ht).1.le h2] at h
      have hd : HasDerivWithinAt y (centralField P (y t)) (Iic T) t := by
        have h' := ((contDiffAt_coord (hyp ▸ point_mem hyb : (c t).val ∈ domain)).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivWithinAt t h
        rw [show fderiv ℝ coord (c t).val = fderiv ℝ coord (point (y t)) by rw [hyp],
          fderiv_coord_comp hyb] at h'
        exact h' 
      obtain ⟨hs, -⟩ := hasDerivWithinAt_central hd hne
      refine (hs.log (norm_ne_zero_iff.2 hne)).congr_deriv ?_
      rw [radialSpeed_of_half_le P (by rw [abs_of_neg (by linarith)]; linarith),
        blend_of_le (hnorm t ht).2.le, Shell.push_of_le_neg (by linarith)]
      field_simp
      ring
    · have hcoord := ((contDiffAt_coord (point_mem hb)).continuousAt.tendsto.comp
        ((continuous_val.tendsto _).comp hlim))
      rw [coord_point hb] at hcoord
      have := (hcoord.norm.log (by rw [norm_single_sign hσ]; norm_num))
      rwa [norm_single_sign hσ, Real.log_one] at this
  obtain ⟨hyb, hyp, hpol, -, hne⟩ := hfacts T le_rfl
  have h1 : ‖y T‖ = 1 := by
    rw [← Real.exp_log (norm_pos_iff.2 hne), hlog, Real.exp_zero]
  have hy2 : y T 2 = polar (y T) := by rw [polar, h1, div_one]
  have hgt : -1 < y T 2 := by
    rw [hy2]
    by_contra hle
    have hp1 : polar (y T) ^ 2 = 1 :=
      le_antisymm ((sq_le_one_iff_abs_le_one _).2 (abs_polar_le_one _))
        (by nlinarith [not_lt.1 hle])
    have hp : field P (c T) = 0 :=
      (field_eq_zero_iff P _).2 (Or.inr ⟨y T, hyb, hyp, h1, hp1⟩)
    rw [eq_pole_of_eq P hC hp hT0 rfl, ← hyp, axial_point hyb, hy2] at hz
    linarith
  obtain ⟨u, τ, hτ, hu⟩ := exists_ascDir_eq h1 hgt (by rw [hy2]; linarith)
  have hcT : (c T).val = innerAsc P.lower u τ := by
    have h2 : Real.tanh τ < -edge := by
      have e : ascDir u τ 2 = Real.tanh τ := by simp [ascDir]
      rw [← e, hu, hy2]
      linarith [Shell.edge_lt]
    rw [innerAsc, innerPath, innerLog, (oneAddTurn_facts hτ.le).2.2.1 h2, mul_zero,
      Real.exp_zero, one_smul, hu, hyp]
  refine ⟨u, ?_⟩
  show _ = equatorPoint (1 + (1 / 4 : ℝ) • graphCircle P.lower.small 0 u)
  rw [← innerAsc_zero]
  refine eq_of_meets P hC hz (γ := innerAsc P.lower u) (fun t ht =>
    ⟨hasDerivAt_innerAsc P hP.2 u ht, innerAsc_mem hP.2 u ht⟩)
    (by simp [axial_innerAsc hP.2 u le_rfl]) (fun t ht => ?_) hT0 (T := T) (τ := τ - T)
    (by linarith) (by rw [hcT, add_sub_cancel])
  rw [axial_innerAsc hP.2 u ht.le]
  have hneg := tanh_neg_of_neg ht
  have := mul_neg_of_pos_of_neg (Real.exp_pos (innerLog P.lower u t)) hneg
  linarith

/-- The ascending discs of the south poles meet the equator in the lower circles. -/
theorem exists_tendsto_lowerPole_iff (P : Twists) (hP : IsAdapted P.lower) (i : Fin 2)
    (p : HoledShell) (hz : axial p.val = 0) :
    (∃ c : ℝ → HoledShell, IsMIntegralCurveOn c (field P) (Iic 0) ∧ c 0 = p ∧
      Tendsto c atBot (𝓝 (lowerPole i))) ↔ ∃ u, p.val = equatorPoint (circleMap P.lower i u) := by
  have hsucc : ∀ (γ : Circle → ℝ → Space) (q : HoledShell),
      (∀ u, ∀ t ≤ (0 : ℝ), HasDerivAt (γ u) (spaceField P (γ u t)) t ∧ γ u t ∈ carrier) →
      (∀ u, Tendsto (γ u) atBot (𝓝 q.val)) → ∀ u, p.val = γ u 0 →
      ∃ c : ℝ → HoledShell, IsMIntegralCurveOn c (field P) (Iic 0) ∧ c 0 = p ∧
        Tendsto c atBot (𝓝 q) := by
    intro γ q hγ hlim u hu
    refine ⟨fun t => mk (γ u (min t 0)) ((hγ u _ (min_le_right t 0)).2),
      (isMIntegralCurveOn_iff (uniqueDiffOn_Iic (0 : ℝ))).2 fun t ht => ?_, ext ?_, ?_⟩
    · have h := (hγ u t (mem_Iic.1 ht)).1.hasDerivWithinAt (s := Iic 0)
      simp only [val_mk, min_eq_left (mem_Iic.1 ht)]
      exact h.congr (fun r hr => by rw [min_eq_left (mem_Iic.1 hr)])
        (by rw [min_eq_left (mem_Iic.1 ht)])
    · simp [hu]
    · refine isEmbedding_val.tendsto_nhds_iff.2 ((hlim u).congr' ?_)
      filter_upwards [eventually_le_atBot (0 : ℝ)] with r hr
      simp [min_eq_left hr]
  constructor
  · rintro ⟨c, hc, rfl, hl⟩
    fin_cases i
    · exact eq_of_tendsto_outerPole P hP hc hz hl
    · exact eq_of_tendsto_innerPole P hP hc hz hl
  · rintro ⟨u, hu⟩
    fin_cases i
    · exact hsucc (outerAsc P.lower) _
        (fun u t ht => ⟨hasDerivAt_outerAsc P hP.1 u ht, outerAsc_mem hP.1 u ht⟩)
        (tendsto_outerAsc P.lower) u (hu.trans (outerAsc_zero P.lower u).symm)
    · exact hsucc (innerAsc P.lower) _
        (fun u t ht => ⟨hasDerivAt_innerAsc P hP.2 u ht, innerAsc_mem hP.2 u ht⟩)
        (tendsto_innerAsc P.lower) u (hu.trans (innerAsc_zero P.lower u).symm)

end Sutured.HoledShell
