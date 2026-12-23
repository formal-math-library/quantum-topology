import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Pushing the plane away from the origin

For a radius squared `R` and a cutoff `L` large against it, a smooth family of radial
diffeomorphisms of the plane minus the origin starts at the identity, is the identity outside the
disc of radius squared `2 L`, moves every point away from the origin and ends outside the disc of
radius squared `R`.
-/

noncomputable section

open Real Set Filter
open scoped Topology ContDiff

namespace Canon.Skein.Plumbing

/-- The squared distance of a point of the plane from the origin. -/
def radiusSq (w : ℝ × ℝ) : ℝ := w.1 ^ 2 + w.2 ^ 2

lemma radiusSq_nonneg (w : ℝ × ℝ) : 0 ≤ radiusSq w := by unfold radiusSq; positivity

lemma radiusSq_pos {w : ℝ × ℝ} (hw : w ≠ 0) : 0 < radiusSq w := by
  rcases (radiusSq_nonneg w).eq_or_lt with h | h
  · have h1 : w.1 ^ 2 = 0 := by unfold radiusSq at h; nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    have h2 : w.2 ^ 2 = 0 := by unfold radiusSq at h; nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    exact absurd (Prod.ext (sq_eq_zero_iff.1 h1) (sq_eq_zero_iff.1 h2)) hw
  · exact h

lemma contDiff_radiusSq : ContDiff ℝ ∞ radiusSq := by unfold radiusSq; fun_prop

lemma radiusSq_smul (k : ℝ) (w : ℝ × ℝ) : radiusSq (k • w) = k ^ 2 * radiusSq w := by
  simp [radiusSq]; ring

/-- Some disc is large enough for a push to the squared radius `R`: the cutoff may be spread so
thin that the pushed squared radius is strictly increasing. -/
lemma exists_cutoff (R : ℝ) :
    ∃ L : ℝ, 0 < L ∧ R ≤ L ∧
      ∀ r ∈ Icc 0 R, ∀ x, 0 < 1 - r * deriv smoothTransition x / L := by
  have hd : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hd.continuousOn
  have hbound : ∀ x, |deriv smoothTransition x| ≤ max C 0 := fun x => by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hC x hx).trans (le_max_left _ _)
    · rcases not_and_or.1 hx with h | h <;> push Not at h
      · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [eventually_lt_nhds h] with y hy
          exact smoothTransition.zero_of_nonpos hy.le
        simp [he.deriv_eq]
      · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [eventually_gt_nhds h] with y hy
          exact smoothTransition.one_of_one_le hy.le
        simp [he.deriv_eq]
  set L := |R| * (max C 0 + 1) + 1 with hL
  have h0 : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨L, by positivity, by nlinarith [le_abs_self R, abs_nonneg R], fun r hr x => ?_⟩
  have hLpos : 0 < L := by positivity
  rw [sub_pos, div_lt_one hLpos]
  nlinarith [(abs_le.1 (hbound x)).2, mul_le_mul_of_nonneg_left (abs_le.1 (hbound x)).2 hr.1,
    mul_le_mul_of_nonneg_right (hr.2.trans (le_abs_self R)) h0, abs_nonneg R]

/-- The data of a push: the squared radius to clear and the cutoff. -/
structure Push where
  /-- The squared radius of the disc that is cleared. -/
  radius : ℝ
  /-- Half the squared radius outside which nothing moves. -/
  cutoff : ℝ
  radius_nonneg : 0 ≤ radius
  cutoff_pos : 0 < cutoff
  radius_le : radius ≤ cutoff
  slope : ∀ r ∈ Icc 0 radius, ∀ x, 0 < 1 - r * deriv smoothTransition x / cutoff

/-- A push clearing any given disc exists. -/
lemma exists_push (R : ℝ) : ∃ P : Push, R ≤ P.radius := by
  obtain ⟨L, hL, hRL, hs⟩ := exists_cutoff (max R 0)
  exact ⟨⟨max R 0, L, le_max_right _ _, hL, hRL, hs⟩, le_max_left _ _⟩

namespace Push

variable (P : Push)

/-- The amount added to the squared radius at time `s`, as a function of the squared radius. -/
def added (s q : ℝ) : ℝ :=
  smoothTransition s * P.radius * smoothTransition (2 - q / P.cutoff)

lemma added_nonneg (s q : ℝ) : 0 ≤ P.added s q :=
  mul_nonneg (mul_nonneg (smoothTransition.nonneg _) P.radius_nonneg) (smoothTransition.nonneg _)

lemma contDiff_added : ContDiff ℝ ∞ fun p : ℝ × ℝ => P.added p.1 p.2 :=
  ((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_snd.div_const _)))

lemma added_zero_time (q : ℝ) : P.added 0 q = 0 := by simp [added]

lemma added_eq_zero (s : ℝ) {q : ℝ} (hq : 2 * P.cutoff ≤ q) : P.added s q = 0 := by
  have h : 2 - q / P.cutoff ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ P.cutoff_pos]; exact hq
  simp [added, smoothTransition.zero_of_nonpos h]

lemma radius_le_add_added_one {q : ℝ} (hq : 0 ≤ q) : P.radius ≤ q + P.added 1 q := by
  rcases le_or_gt q P.cutoff with h | h
  · have h1 : 1 ≤ 2 - q / P.cutoff := by
      have : q / P.cutoff ≤ 1 := (div_le_one P.cutoff_pos).2 h
      linarith
    simp [added, smoothTransition.one, smoothTransition.one_of_one_le h1, hq]
  · linarith [P.radius_le, P.added_nonneg 1 q]

lemma deriv_add_added_pos (s q : ℝ) : 0 < deriv (fun q => q + P.added s q) q := by
  have hinner : HasDerivAt (fun q : ℝ => 2 - q / P.cutoff) (-(1 / P.cutoff)) q :=
    ((hasDerivAt_id q).div_const P.cutoff).const_sub 2
  have hσ := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (2 - q / P.cutoff)).hasDerivAt.comp q hinner
  have h := (hasDerivAt_id q).fun_add (hσ.const_mul (smoothTransition s * P.radius))
  rw [show (fun q => q + P.added s q) = fun y => id y + smoothTransition s * P.radius *
    (smoothTransition ∘ fun q => 2 - q / P.cutoff) y from funext fun y => rfl, h.deriv]
  have := P.slope (smoothTransition s * P.radius)
    ⟨mul_nonneg (smoothTransition.nonneg _) P.radius_nonneg,
      mul_le_of_le_one_left P.radius_nonneg (smoothTransition.le_one _)⟩ (2 - q / P.cutoff)
  linear_combination this

lemma strictMono_add_added (s : ℝ) : StrictMono fun q => q + P.added s q :=
  strictMono_of_deriv_pos (P.deriv_add_added_pos s)

/-- The factor by which the push at time `s` scales the point `w`. -/
def factor (s : ℝ) (w : ℝ × ℝ) : ℝ := √(1 + P.added s (radiusSq w) / radiusSq w)

/-- The push at time `s`; it is of interest away from the origin only. -/
def toFun (s : ℝ) (w : ℝ × ℝ) : ℝ × ℝ := P.factor s w • w

lemma one_le_factor (s : ℝ) (w : ℝ × ℝ) : 1 ≤ P.factor s w := by
  rw [factor, Real.one_le_sqrt]
  linarith [div_nonneg (P.added_nonneg s (radiusSq w)) (radiusSq_nonneg w)]

lemma toFun_eq_self {s : ℝ} {w : ℝ × ℝ} (h : P.added s (radiusSq w) = 0) : P.toFun s w = w := by
  simp [toFun, factor, h]

lemma toFun_zero (w : ℝ × ℝ) : P.toFun 0 w = w := P.toFun_eq_self (P.added_zero_time _)

lemma toFun_eq_self_of_le (s : ℝ) {w : ℝ × ℝ} (h : 2 * P.cutoff ≤ radiusSq w) :
    P.toFun s w = w :=
  P.toFun_eq_self (P.added_eq_zero s h)

lemma toFun_ne_zero (s : ℝ) {w : ℝ × ℝ} (hw : w ≠ 0) : P.toFun s w ≠ 0 :=
  smul_ne_zero (zero_lt_one.trans_le (P.one_le_factor s w)).ne' hw

lemma radiusSq_toFun (s : ℝ) {w : ℝ × ℝ} (hw : w ≠ 0) :
    radiusSq (P.toFun s w) = radiusSq w + P.added s (radiusSq w) := by
  have hq := radiusSq_pos hw
  have := P.added_nonneg s (radiusSq w)
  rw [toFun, radiusSq_smul, factor, Real.sq_sqrt (by positivity)]
  field_simp

lemma sq_le_sq_toFun (s : ℝ) (w : ℝ × ℝ) :
    w.1 ^ 2 ≤ (P.toFun s w).1 ^ 2 ∧ w.2 ^ 2 ≤ (P.toFun s w).2 ^ 2 := by
  have h := P.one_le_factor s w
  have h2 : 1 ≤ P.factor s w ^ 2 := one_le_pow₀ h
  simp only [toFun, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]
  exact ⟨le_mul_of_one_le_left (sq_nonneg _) h2, le_mul_of_one_le_left (sq_nonneg _) h2⟩

lemma injOn_toFun (s : ℝ) : InjOn (P.toFun s) {w | w ≠ 0} := fun v hv w hw h => by
  have hq : radiusSq v = radiusSq w := (P.strictMono_add_added s).injective <| by
    simpa only [← P.radiusSq_toFun s hv, ← P.radiusSq_toFun s hw] using congrArg radiusSq h
  have hk : P.factor s v = P.factor s w := by simp [factor, hq]
  rw [toFun, toFun, hk] at h
  exact smul_right_injective _ (zero_lt_one.trans_le (P.one_le_factor s w)).ne' h

lemma contDiffAt_factor {p : ℝ × (ℝ × ℝ)} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => P.factor p.1 p.2) p := by
  have hq : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => radiusSq p.2 :=
    contDiff_radiusSq.comp contDiff_snd
  refine ContDiffAt.sqrt (contDiffAt_const.add (ContDiffAt.div
    (P.contDiff_added.comp (contDiff_fst.prodMk hq)).contDiffAt hq.contDiffAt
    (radiusSq_pos hp).ne')) ?_
  have := div_nonneg (P.added_nonneg p.1 (radiusSq p.2)) (radiusSq_nonneg p.2)
  exact (show (0 : ℝ) < 1 + P.added p.1 (radiusSq p.2) / radiusSq p.2 by linarith).ne'

lemma contDiffAt_toFun {p : ℝ × (ℝ × ℝ)} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => P.toFun p.1 p.2) p :=
  (P.contDiffAt_factor hp).smul contDiffAt_snd

lemma differentiableAt_factor (s : ℝ) {w : ℝ × ℝ} (hw : w ≠ 0) :
    DifferentiableAt ℝ (P.factor s) w :=
  ((P.contDiffAt_factor (p := (s, w)) hw).comp w
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)

lemma injective_fderiv_toFun (s : ℝ) {w : ℝ × ℝ} (hw : w ≠ 0) :
    Function.Injective (fderiv ℝ (P.toFun s) w) := by
  have hk := (P.differentiableAt_factor s hw).hasFDerivAt
  have hD := hk.fun_smul (hasFDerivAt_id w)
  rw [show P.toFun s = fun v => P.factor s v • id v from rfl, hD.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv0 := hv
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.smulRight_apply] at hv
  set k := P.factor s w
  set c := fderiv ℝ (P.factor s) w v
  have hk0 : 0 < k := zero_lt_one.trans_le (P.one_le_factor s w)
  have h1 : k * v.1 + c * w.1 = 0 := by simpa using congrArg Prod.fst hv
  have h2 : k * v.2 + c * w.2 = 0 := by simpa using congrArg Prod.snd hv
  -- the squared radius of the image is an increasing function of the squared radius
  have hF : HasDerivAt (fun t : ℝ => radiusSq w + 2 * t * (w.1 * v.1 + w.2 * v.2) +
      t ^ 2 * radiusSq v) (2 * (w.1 * v.1 + w.2 * v.2)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => radiusSq w + 2 * t * (w.1 * v.1 + w.2 * v.2))
        (2 * (w.1 * v.1 + w.2 * v.2)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const
        (w.1 * v.1 + w.2 * v.2)).const_add (radiusSq w)
    simpa using hlin.fun_add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (radiusSq v))
  have hline : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  have hleft : HasDerivAt (fun t : ℝ => radiusSq (P.toFun s (w + t • v))) 0 0 := by
    have hpush : HasDerivAt (fun t : ℝ => P.toFun s (w + t • v)) 0 0 := by
      have h := hD.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
      rw [hv0] at h
      exact h
    simpa [Function.comp_def] using (contDiff_radiusSq.differentiable (by simp)
      (P.toFun s (w + (0 : ℝ) • v))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpush
  have hadd : Differentiable ℝ fun q => q + P.added s q :=
    differentiable_id.fun_add ((P.contDiff_added.comp (contDiff_const.prodMk contDiff_id)
      ).differentiable (by simp))
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), w + t • v ≠ 0 :=
    hline.continuousAt.eventually_ne (by simpa using hw)
  have hright : HasDerivAt (fun t : ℝ => radiusSq (P.toFun s (w + t • v)))
      (deriv (fun q => q + P.added s q) (radiusSq w) * (2 * (w.1 * v.1 + w.2 * v.2))) 0 := by
    have h0 : radiusSq w + 2 * 0 * (w.1 * v.1 + w.2 * v.2) + 0 ^ 2 * radiusSq v = radiusSq w := by
      ring
    refine (((hadd _).hasDerivAt).comp_of_eq (0 : ℝ) hF h0.symm).congr_of_eventuallyEq ?_
    filter_upwards [hne] with t ht
    rw [P.radiusSq_toFun s ht, Function.comp_apply]
    have : radiusSq (w + t • v) =
        radiusSq w + 2 * t * (w.1 * v.1 + w.2 * v.2) + t ^ 2 * radiusSq v := by
      simp [radiusSq]; ring
    rw [this]
  have horth := hright.unique hleft
  have hdot : w.1 * v.1 + w.2 * v.2 = 0 := by
    rcases mul_eq_zero.1 horth with h | h
    · exact absurd h (P.deriv_add_added_pos s _).ne'
    · linarith
  have hc : c * radiusSq w = 0 := by
    unfold radiusSq
    linear_combination w.1 * h1 + w.2 * h2 - k * hdot
  rw [(mul_eq_zero.1 hc).resolve_right (radiusSq_pos hw).ne'] at h1 h2
  simp only [zero_mul, add_zero, mul_eq_zero, hk0.ne', false_or] at h1 h2
  exact Prod.ext h1 h2

end Push

end Canon.Skein.Plumbing

end
