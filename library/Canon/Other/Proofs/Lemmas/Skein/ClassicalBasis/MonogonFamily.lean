import Canon.Other.Proofs.Lemmas.Analysis.ParametricIntegral
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.MonogonSectorCoords
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Turning and shrinking a monogon

In coordinates in which the disc of a monogon is the disc of radius one about `1`, the edge is
`2 cos δ · exp (i δ)`. Scaling the radius by `r` and turning `δ` to `ψ + λ δ` keeps it in the disc
when `r ≤ λ ≤ 1` and `|ψ| ≤ (1 - λ) π / 2`. Through the smooth difference quotient of the change to
sector coordinates these arcs are smooth up to their ends, also as a family.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The parameter of the circle through the origin. -/
def sweepParam (t : ℝ) : ℝ := π * (t - 1 / 2)

/-- The radius on the scaled circle. -/
def sweepRadius (r t : ℝ) : ℝ := r * (2 * Real.cos (sweepParam t))

/-- The angle on the turned circle. -/
def sweepAngle (ψ l t : ℝ) : ℝ := ψ + l * sweepParam t

/-- The scaled and turned circle through the origin. -/
def sweepPoint (r ψ l t : ℝ) : ℂ := argPoint (sweepRadius r t) (sweepAngle ψ l t)

/-- The parameters at which the turned circle stays in the disc. -/
def IsSweep (r ψ l : ℝ) : Prop := 0 < r ∧ r ≤ l ∧ l ≤ 1 ∧ |ψ| ≤ (1 - l) * (π / 2)

lemma sweepParam_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |sweepParam t| ≤ π / 2 := by
  rw [sweepParam, abs_mul, abs_of_pos Real.pi_pos]
  nlinarith [abs_le.2 (show -(1 / 2 : ℝ) ≤ t - 1 / 2 ∧ t - 1 / 2 ≤ 1 / 2 from
    ⟨by linarith [ht.1], by linarith [ht.2]⟩), Real.pi_pos]

lemma sweepParam_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : |sweepParam t| < π / 2 := by
  rw [sweepParam, abs_mul, abs_of_pos Real.pi_pos]
  nlinarith [abs_lt.2 (show -(1 / 2 : ℝ) < t - 1 / 2 ∧ t - 1 / 2 < 1 / 2 from
    ⟨by linarith [ht.1], by linarith [ht.2]⟩), Real.pi_pos]

lemma sweepParam_endParam (β : Bool) : sweepParam (endParam β) = bif β then π / 2 else -(π / 2) :=
    by
  cases β <;> simp [sweepParam, endParam] <;> ring

lemma sweepRadius_endParam (r : ℝ) (β : Bool) : sweepRadius r (endParam β) = 0 := by
  rw [sweepRadius, sweepParam_endParam]
  cases β <;> simp

lemma mul_sin_le_sin_mul {l x : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc 0 π) :
    l * Real.sin x ≤ Real.sin (l * x) := by
  have h := strictConcaveOn_sin_Icc.concaveOn.2 (left_mem_Icc.2 Real.pi_pos.le) hx
    (sub_nonneg.2 hl.2) hl.1 (sub_add_cancel 1 l)
  simpa using h

namespace IsSweep

variable {r ψ l : ℝ} (h : IsSweep r ψ l) {t : ℝ}
include h

lemma pos : 0 < l := h.1.trans_le h.2.1

lemma abs_angle_le (ht : t ∈ Icc (0 : ℝ) 1) : |sweepAngle ψ l t| ≤ π / 2 := by
  have h1 := abs_add_le ψ (l * sweepParam t)
  rw [abs_mul, abs_of_pos h.pos] at h1
  have := mul_le_mul_of_nonneg_left (sweepParam_mem ht) h.pos.le
  rw [sweepAngle]
  linarith [h.2.2.2]

lemma abs_angle_lt (ht : t ∈ Ioo (0 : ℝ) 1) : |sweepAngle ψ l t| < π / 2 := by
  have h1 := abs_add_le ψ (l * sweepParam t)
  rw [abs_mul, abs_of_pos h.pos] at h1
  have := mul_lt_mul_of_pos_left (sweepParam_mem_Ioo ht) h.pos
  rw [sweepAngle]
  linarith [h.2.2.2]

lemma radius_nonneg (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ sweepRadius r t :=
  mul_nonneg h.1.le (mul_nonneg zero_le_two (Real.cos_nonneg_of_mem_Icc
      (abs_le.1 (sweepParam_mem ht))))

lemma radius_pos (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < sweepRadius r t :=
  mul_pos h.1 (mul_pos two_pos (Real.cos_pos_of_mem_Ioo (abs_lt.1 (sweepParam_mem_Ioo ht))))

lemma radius_le (ht : t ∈ Icc (0 : ℝ) 1) :
    sweepRadius r t ≤ 2 * Real.cos (sweepAngle ψ l t) := by
  set x := π / 2 - |sweepParam t|
  have hx : x ∈ Icc 0 π := ⟨sub_nonneg.2 (sweepParam_mem ht),
    show π / 2 - |sweepParam t| ≤ π by linarith [abs_nonneg (sweepParam t), Real.pi_pos]⟩
  have hb : |sweepAngle ψ l t| ≤ π / 2 - l * x := by
    have h1 := abs_add_le ψ (l * sweepParam t)
    rw [abs_mul, abs_of_pos h.pos] at h1
    rw [sweepAngle, show l * x = l * (π / 2) - l * |sweepParam t| from mul_sub _ _ _]
    linarith [h.2.2.2]
  have hc : Real.sin (l * x) ≤ Real.cos (sweepAngle ψ l t) := by
    rw [← Real.cos_abs (sweepAngle ψ l t), ← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [mul_le_of_le_one_left hx.1 h.2.2.1, hx.2, mul_nonneg h.pos.le hx.1,
        Real.pi_pos]) hb
  have hs : Real.cos (sweepParam t) = Real.sin x := by
    rw [Real.sin_pi_div_two_sub, Real.cos_abs]
  have := mul_sin_le_sin_mul ⟨h.pos.le, h.2.2.1⟩ hx
  have h0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_mem_Icc hx
  rw [sweepRadius, hs]
  nlinarith [h.2.1]

lemma injOn : InjOn (sweepPoint r ψ l) (Ioo 0 1) := by
  intro s hs t ht e
  obtain ⟨-, k, hk⟩ := (argPoint_eq_iff (h.radius_pos hs) (h.radius_pos ht).le).1 e
  have h1 := abs_lt.1 (h.abs_angle_lt hs)
  have h2 := abs_lt.1 (h.abs_angle_lt ht)
  have k1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [Real.pi_pos]
  have k2 : (((-1) : ℤ) : ℝ) < k := by push_cast; nlinarith [Real.pi_pos]
  norm_cast at k1 k2
  obtain rfl : k = 0 := by omega
  simp only [Int.cast_zero, zero_mul, add_zero, sweepAngle, sweepParam, add_right_inj,
    mul_eq_mul_left_iff, h.pos.ne', Real.pi_ne_zero, or_false, sub_left_inj] at hk
  exact hk.symm

end IsSweep

lemma mem_closedBall_one_of_le {ρ φ : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ 2 * Real.cos φ) :
    argPoint ρ φ ∈ closedBall (1 : ℂ) 1 := by
  rw [mem_closedBall, dist_eq_norm, ← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  have h1 := Real.sin_sq_add_cos_sq φ
  simp only [argPoint, Circle.coe_exp, Complex.sub_re, Complex.sub_im, Complex.smul_re,
    Complex.smul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re,
    Complex.one_im, smul_eq_mul, sub_zero]
  nlinarith [mul_le_mul_of_nonneg_left h hρ]

lemma IsSweep.mem_closedBall {r ψ l t : ℝ} (h : IsSweep r ψ l) (ht : t ∈ Icc (0 : ℝ) 1) :
    sweepPoint r ψ l t ∈ closedBall (1 : ℂ) 1 :=
  mem_closedBall_one_of_le (h.radius_nonneg ht) (h.radius_le ht)

lemma IsSweep.ne_zero {r ψ l t : ℝ} (h : IsSweep r ψ l) (ht : t ∈ Ioo (0 : ℝ) 1) :
    sweepPoint r ψ l t ≠ 0 :=
  norm_ne_zero_iff.1 (by
    rw [sweepPoint, norm_argPoint]; exact (abs_pos.2 (h.radius_pos ht).ne').ne')

/-- Coordinates for the disc of a monogon with a corner at `m`. -/
structure MonogonChart (f : closedBall (0 : ℂ) 1 → S.carrier) (m : S.carrier) where
  /-- The radius of the sector. -/
  radius : ℝ
  /-- The lower angle. -/
  lower : ℝ → ℝ
  /-- The upper angle. -/
  upper : ℝ → ℝ
  /-- The sector coordinates. -/
  sector : CornerSector f m
  /-- The round coordinates. -/
  param : CornerParam sector
  isDiscSector : IsDiscSector m f radius lower upper
  radius_eq : sector.radius = radius
  map_eq : ∀ v, sector.map v = cornerInv m (sectorPlane lower upper v)
  subset_freePoints : range f \ {m} ⊆ S.freePoints
  mem_marked : m ∈ S.marked

/-- An arc bounding an empty disc has such coordinates. -/
theorem CurveDiagram.exists_monogonChart {D : CurveDiagram S} {i : Fin D.numCurves}
    (hi : D.isArc i = true) (hd : D.BoundsDisc i 0) :
    ∃ f : closedBall (0 : ℂ) 1 → S.carrier, IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = D.component i ∧ Nonempty (MonogonChart f (D.curve i 0)) := by
  obtain ⟨f, hf, hfe, hf0⟩ := hd
  rw [ncard_eq_zero (S.marked.finite_toSet.subset inter_subset_right),
      ← disjoint_iff_inter_eq_empty]
    at hf0
  obtain ⟨R, a, b, T, h₁, h₂, h₃⟩ := exists_cornerSector hi hf hfe
  have hm := (curve_one_eq_curve_zero hi hf hfe).2
  obtain ⟨P⟩ := nonempty_cornerParam hf hfe hf0 hm T
  exact ⟨f, hf, hfe, ⟨⟨R, a, b, T, P, h₁, h₂, h₃, range_diff_subset_freePoints hf hfe hf0 hm,
    (hm.symm.subset (mem_singleton _)).2⟩⟩⟩

namespace MonogonChart

variable {f : closedBall (0 : ℂ) 1 → S.carrier} {m : S.carrier} (M : MonogonChart f m)

/-- The round coordinates of the disc. -/
abbrev round : ℂ → S.carrier := M.param.map

/-- The difference quotient of the change to sector coordinates, by radius and angle. -/
def quotient (q : ℝ × ℝ) : ℂ := hadamardSlope M.param.flat 0 (q.1, (Circle.exp q.2 : ℂ))

/-- The radius and the angle in the centred chart, by radius and angle in round coordinates. -/
def polarData (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 * ‖M.quotient q‖,
    cornerAngle M.lower M.upper (q.1 * ‖M.quotient q‖) (M.quotient q).arg)

lemma contDiff_quotient : ContDiff ℝ ∞ M.quotient :=
  (contDiff_hadamardSlope M.param.contDiff_flat 0).comp
    (contDiff_fst.prodMk (by
      simp only [Circle.coe_exp]
      exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))

lemma smul_quotient (ρ φ : ℝ) : ρ • M.quotient (ρ, φ) = M.param.flat (argPoint ρ φ) := by
  rw [quotient, smul_hadamardSlope M.param.contDiff_flat, zero_add, M.param.flat_zero, sub_zero,
    argPoint]

lemma quotient_zero (φ : ℝ) : M.quotient (0, φ) = fderiv ℝ M.param.flat 0 (Circle.exp φ : ℂ) :=
  hadamardSlope_zero 0 _

/-- The derivative of the change maps the closed right half plane into itself. -/
lemma re_fderiv_nonneg {v : ℂ} (hv : 0 ≤ v.re) : 0 ≤ (fderiv ℝ M.param.flat 0 v).re := by
  set h := M.param.flat
  have key : ∀ w : ℂ, 0 < w.re → 0 ≤ (fderiv ℝ h 0 w).re := fun w hw => by
    have hlim : Tendsto (fun τ : ℝ => (hadamardSlope h 0 (τ, w)).re) (𝓝[>] 0)
        (𝓝 (fderiv ℝ h 0 w).re) := by
      have hc : Continuous fun τ : ℝ => (hadamardSlope h 0 (τ, w)).re :=
        Complex.continuous_re.comp ((contDiff_hadamardSlope M.param.contDiff_flat 0).continuous.comp
          (Continuous.prodMk_left w))
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [hadamardSlope_zero] at this
    refine ge_of_tendsto hlim ?_
    have hb : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ • w ∈ closedBall (1 : ℂ) 1 ∩ ball 0 M.param.flatRadius := by
      have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), τ • w ∈ ball (0 : ℂ) M.param.flatRadius :=
        ((show Continuous fun τ : ℝ => τ • w by fun_prop).tendsto' 0 0 (zero_smul ℝ w)).eventually
          (ball_mem_nhds _ M.param.flatRadius_pos)
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds,
        Ioo_mem_nhdsGT (show 0 < 2 * w.re / (Complex.normSq w + 1) from
          div_pos (by linarith) (by linarith [Complex.normSq_nonneg w]))] with τ h1 hτ
      refine ⟨?_, h1⟩
      rw [mem_closedBall, dist_eq_norm, ← sq_le_one_iff₀ (norm_nonneg _),
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        Complex.one_re, Complex.one_im, sub_zero]
      have h2 := (lt_div_iff₀ (by linarith [Complex.normSq_nonneg w])).1 hτ.2
      rw [Complex.normSq_apply] at h2
      nlinarith [mul_lt_mul_of_pos_left h2 hτ.1, mul_pos hτ.1 hτ.1]
    filter_upwards [hb, self_mem_nhdsWithin] with τ hτ hτ0
    have hne : τ • w ≠ 0 := smul_ne_zero (ne_of_gt hτ0) fun e => by simp [e] at hw
    have h2 := (M.param.flat_mem _ hτ hne).1.1
    have h3 := smul_hadamardSlope M.param.contDiff_flat 0 τ w
    rw [zero_add, M.param.flat_zero, sub_zero] at h3
    rw [show M.param.flat (τ • w) = τ • hadamardSlope h 0 (τ, w) from h3.symm, Complex.smul_re,
      smul_eq_mul] at h2
    exact nonneg_of_mul_nonneg_right h2 hτ0
  have hlim : Tendsto (fun e : ℝ => (fderiv ℝ h 0 (v + e • (1 : ℂ))).re) (𝓝[>] 0)
      (𝓝 (fderiv ℝ h 0 v).re) :=
    ((Complex.continuous_re.comp ((fderiv ℝ h 0).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const)))).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  exact key _ (by simpa using add_pos_of_nonneg_of_pos hv he)

/-- The radii and angles at which the sector coordinates are valid. -/
def flatDomain : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ q.1 < M.param.flatRadius ∧ q.1 ≤ 2 * Real.cos q.2 ∧ |q.2| ≤ π / 2}

lemma quotient_mem {q : ℝ × ℝ} (hq : q ∈ M.flatDomain) :
    0 ≤ (M.quotient q).re ∧ M.quotient q ∈ Complex.slitPlane ∧
      q.1 * ‖M.quotient q‖ ∈ Ico 0 M.radius ∧ (0 < q.1 → 0 < q.1 * ‖M.quotient q‖) := by
  obtain ⟨ρ, φ⟩ := q
  obtain ⟨h0, hδ, hle, hφ⟩ := hq
  have hR := M.isDiscSector.1.isChartRadius.1
  suffices h : 0 ≤ (M.quotient (ρ, φ)).re ∧ M.quotient (ρ, φ) ≠ 0 ∧
      ρ * ‖M.quotient (ρ, φ)‖ < M.radius by
    refine ⟨h.1, ?_, ⟨mul_nonneg h0 (norm_nonneg _), h.2.2⟩,
      fun hρ => mul_pos hρ (norm_pos_iff.2 h.2.1)⟩
    rcases h.1.eq_or_lt with e | e
    · exact .inr fun him => h.2.1 (Complex.ext e.symm him)
    · exact .inl e
  rcases h0.eq_or_lt with he | hpos
  · obtain rfl : 0 = ρ := he
    rw [quotient_zero, zero_mul]
    refine ⟨M.re_fderiv_nonneg ?_, fun e => Circle.coe_ne_zero _
      (M.param.injective_fderiv_flat (e.trans (map_zero _).symm)), hR⟩
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_mem_Icc (abs_le.1 hφ)
  · have hn : ‖argPoint ρ φ‖ = ρ := by rw [norm_argPoint, abs_of_pos hpos]
    obtain ⟨⟨hre, hne, hnr⟩, -⟩ := M.param.flat_mem (argPoint ρ φ)
      ⟨mem_closedBall_one_of_le h0 hle, by rw [mem_ball_zero_iff, hn]; exact hδ⟩
      (norm_ne_zero_iff.1 (by rw [hn]; exact hpos.ne'))
    rw [← smul_quotient] at hre hne hnr
    rw [Complex.smul_re, smul_eq_mul] at hre
    rw [norm_smul, Real.norm_of_nonneg h0, M.radius_eq] at hnr
    exact ⟨nonneg_of_mul_nonneg_right hre hpos, (smul_ne_zero_iff.1 hne).2, by linarith⟩

lemma polarData_mem {q : ℝ × ℝ} (hq : q ∈ M.flatDomain) :
    (M.polarData q).1 ∈ Ico 0 M.radius ∧
      (M.polarData q).2 ∈ Icc (M.lower (M.polarData q).1) (M.upper (M.polarData q).1) ∧
      ‖argPoint (M.polarData q).1 (M.polarData q).2‖ ≤ M.radius ∧
      0 ≤ (argPoint (M.polarData q).1 (M.polarData q).2).re + cornerHeight m := by
  obtain ⟨hre, -, hn, -⟩ := M.quotient_mem hq
  have hI := Ico_subset_Icc_self hn
  have hang : (M.polarData q).2 ∈ Icc (M.lower (M.polarData q).1) (M.upper (M.polarData q).1) :=
    cornerAngle_mem_Icc (M.isDiscSector.1.lt _ hI).le (arg_mem_of_re_nonneg hre)
  refine ⟨hn, hang, by
      rw [norm_argPoint, abs_of_nonneg (show 0 ≤ (M.polarData q).1 from hn.1)]; exact hn.2.le,
    re_add_nonneg_argPoint M.isDiscSector.1.isChartRadius hI fun hm => ?_⟩
  obtain ⟨h1, h2⟩ := M.isDiscSector.1.mem_Ioo hm _ hI
  exact ⟨h1.le.trans hang.1, hang.2.trans h2.le⟩

/-- Near the corner the round coordinates are given by the polar data. -/
lemma round_eq {q : ℝ × ℝ} (hq : q ∈ M.flatDomain) :
    M.round (argPoint q.1 q.2) = cornerInv m (argPoint (M.polarData q).1 (M.polarData q).2) :=
        by
  rcases hq.1.eq_or_lt with he | hpos
  · simp [polarData, ← he, M.param.map_zero, cornerInv_zero]
  have hn : ‖argPoint q.1 q.2‖ = q.1 := by rw [norm_argPoint, abs_of_pos hpos]
  rw [show M.round (argPoint q.1 q.2) = _ from (M.param.flat_mem (argPoint q.1 q.2)
    ⟨mem_closedBall_one_of_le hq.1 hq.2.2.1, by rw [mem_ball_zero_iff, hn]; exact hq.2.1⟩
    (norm_ne_zero_iff.1 (by rw [hn]; exact hpos.ne'))).2, M.map_eq, ← smul_quotient, sectorPlane]
  simp only [polarData, norm_smul, Real.norm_of_nonneg hq.1]
  rw [Complex.real_smul, Complex.arg_real_mul _ hpos]

lemma contDiffOn_polarData : ContDiffOn ℝ ∞ M.polarData M.flatDomain := fun q hq => by
  obtain ⟨-, hslit, hn, -⟩ := M.quotient_mem hq
  have hQ := M.contDiff_quotient.contDiffWithinAt (s := M.flatDomain) (x := q)
  have hN : ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ => q.1 * ‖M.quotient q‖) M.flatDomain q :=
    contDiff_fst.contDiffWithinAt.mul
      ((contDiffAt_norm ℝ (Complex.slitPlane_ne_zero hslit)).comp_contDiffWithinAt q hQ)
  have harg : ContDiffWithinAt ℝ ∞ (fun q => (M.quotient q).arg) M.flatDomain q := by
    have h1 : ContDiffWithinAt ℝ ∞ (fun q => (Complex.log (M.quotient q)).im) M.flatDomain q :=
      Complex.imCLM.contDiff.contDiffAt.comp_contDiffWithinAt q
        (((Complex.contDiffAt_log (n := ∞) hslit).restrict_scalars ℝ).comp_contDiffWithinAt q hQ)
    simpa only [Complex.log_im] using h1
  have hmaps : MapsTo (fun q : ℝ × ℝ => q.1 * ‖M.quotient q‖) M.flatDomain (Icc 0 M.radius) :=
    fun q hq => Ico_subset_Icc_self (M.quotient_mem hq).2.2.1
  have ha := (M.isDiscSector.1.contDiffOn_fst _ (hmaps hq)).comp q hN hmaps
  have hb := (M.isDiscSector.1.contDiffOn_snd _ (hmaps hq)).comp q hN hmaps
  exact hN.prodMk (ha.add (((harg.div_const π).add contDiffWithinAt_const).mul (hb.sub ha)))

/-- The swept arc. -/
def arc (r ψ l t : ℝ) : S.carrier := M.round (sweepPoint r ψ l t)

lemma mem_flatDomain {r ψ l t : ℝ} (h : IsSweep r ψ l) (ht : t ∈ Icc (0 : ℝ) 1)
    (hδ : sweepRadius r t < M.param.flatRadius) :
    (sweepRadius r t, sweepAngle ψ l t) ∈ M.flatDomain :=
  ⟨h.radius_nonneg ht, hδ, h.radius_le ht, h.abs_angle_le ht⟩

lemma contMDiffOn_arc {r ψ l : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hψ : ContDiff ℝ ∞ ψ)
    (hl : ContDiff ℝ ∞ l) (h : ∀ s, IsSweep (r s) (ψ s) (l s)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun p : ℝ × ℝ => M.arc (r p.1) (ψ p.1) (l p.1) p.2) (univ ×ˢ Icc 0 1) := by
  suffices key : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
      (fun p : ℝ × ℝ => M.arc (r p.1) (ψ p.1) (l p.1) p.2) (univ ×ˢ Icc 0 1) by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at key
    exact key
  set q : ℝ × ℝ → ℝ × ℝ := fun p => (sweepRadius (r p.1) p.2, sweepAngle (ψ p.1) (l p.1) p.2)
  have hparam : ContDiff ℝ ∞ fun p : ℝ × ℝ => sweepParam p.2 :=
    contDiff_const.mul (contDiff_snd.sub contDiff_const)
  have hq : ContDiff ℝ ∞ q :=
    ((hr.comp contDiff_fst).mul (contDiff_const.mul (Real.contDiff_cos.comp hparam))).prodMk
      ((hψ.comp contDiff_fst).add ((hl.comp contDiff_fst).mul hparam))
  intro p hp
  by_cases hδ : sweepRadius (r p.1) p.2 < M.param.flatRadius
  · set U := univ ×ˢ Icc 0 1 ∩ {p | (q p).1 < M.param.flatRadius}
    have hU : U ∈ 𝓝[univ ×ˢ Icc 0 1] p :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt (continuous_fst.comp hq.continuous) continuous_const).mem_nhds hδ))
    have hmaps : MapsTo q U M.flatDomain := fun p hp => M.mem_flatDomain (h p.1) hp.1.2 hp.2
    have hZ : ContDiffOn ℝ ∞ (fun p => Complex.orthonormalBasisOneI.repr
        (argPoint (M.polarData (q p)).1 (M.polarData (q p)).2)) U :=
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (contDiff_argPoint.comp_contDiffOn (M.contDiffOn_polarData.comp hq.contDiffOn hmaps))
    have hon : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
        (fun p : ℝ × ℝ => M.arc (r p.1) (ψ p.1) (l p.1) p.2) U :=
      ((PlaneCoords.chart m (.refl ℝ _)).contMDiffOn_invFun.comp hZ.contMDiffOn fun p hp => by
        obtain ⟨-, -, h1, h2⟩ := M.polarData_mem (hmaps hp)
        exact M.isDiscSector.1.isChartRadius.2.2 _ h1 h2).congr
          fun p hp => M.round_eq (hmaps hp)
    exact (hon p ⟨hp, hδ⟩).mono_of_mem_nhdsWithin hU
  · have hne : sweepPoint (r p.1) (ψ p.1) (l p.1) p.2 ≠ 0 := by
      rw [← norm_ne_zero_iff, sweepPoint, norm_argPoint]
      exact (abs_pos.2 fun e => hδ (by rw [e]; exact M.param.flatRadius_pos)).ne'
    have hmem := M.param.subset_dom ⟨(h p.1).mem_closedBall hp.2, hne⟩
    exact ((M.param.contMDiffAt _ hmem).comp p
      ((contDiff_argPoint.comp hq).contMDiff.contMDiffAt)).contMDiffWithinAt

lemma arc_endParam (r ψ l : ℝ) (β : Bool) : M.arc r ψ l (endParam β) = m := by
  rw [arc, sweepPoint, sweepRadius_endParam, argPoint_zero]
  exact M.param.map_zero

lemma arc_mem {r ψ l t : ℝ} (h : IsSweep r ψ l) (ht : t ∈ Icc (0 : ℝ) 1) :
    M.arc r ψ l t ∈ range f :=
  M.param.image_closedBall.subset (mem_image_of_mem _ (h.mem_closedBall ht))

lemma arc_mem_freePoints {r ψ l t : ℝ} (h : IsSweep r ψ l) (ht : t ∈ Ioo (0 : ℝ) 1) :
    M.arc r ψ l t ∈ S.freePoints :=
  M.subset_freePoints ⟨M.arc_mem h (Ioo_subset_Icc_self ht), fun e =>
    h.ne_zero ht (M.param.injOn (h.mem_closedBall (Ioo_subset_Icc_self ht))
      (mem_closedBall.2 (by simp)) (e.trans M.param.map_zero.symm))⟩

lemma arc_injOn {r ψ l : ℝ} (h : IsSweep r ψ l) : InjOn (M.arc r ψ l) (Ioo 0 1) :=
  fun _ hs _ ht e => h.injOn hs ht (M.param.injOn (h.mem_closedBall (Ioo_subset_Icc_self hs))
    (h.mem_closedBall (Ioo_subset_Icc_self ht)) e)

end MonogonChart

end Canon.MarkedSurface

end
