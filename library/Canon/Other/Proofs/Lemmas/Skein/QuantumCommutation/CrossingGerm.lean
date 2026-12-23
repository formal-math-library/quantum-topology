import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Tube
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Corner
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.GermBand
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Angles
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy

/-!
# The germ of two curves at a crossing

Two transverse curves are the axes of a germ of coordinates at each common point, which is positive
exactly if the second curve crosses to the positive side of the first. Bands are read in angle
coordinates, and the parameters of a curve may be moved so that two given crossings are half a
period apart.
-/

noncomputable section

open Real Set Function Filter Module
open scoped Manifold ContDiff Topology

namespace Canon.QuantumCommutation

open Skein Skein.Torus Skein.Plumbing

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F}

private lemma finrank_two : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] finrank_two

/-- A germ of a map of the plane with two given curves as its axes. -/
structure IsCrossingGerm (c d : SimpleClosedCurve (𝓡 2) F) (a b : ℝ) (g : ℝ × ℝ → F) : Prop where
  smooth : ∀ᶠ q in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g q
  bijective : Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0)
  fst_axis : ∀ᶠ u in 𝓝 0, g (u, 0) = c (a + u)
  snd_axis : ∀ᶠ v in 𝓝 0, g (0, v) = d (b + v)

/-- At every crossing of transverse curves there is a crossing germ. -/
theorem exists_isCrossingGerm (o : ManifoldOrientation (𝓡 2) F)
    {c d : SimpleClosedCurve (𝓡 2) F} (ht : c.IsTransverse d) {a b : ℝ} (h : c a = d b) :
    ∃ g, IsCrossingGerm c d a b g := by
  obtain ⟨g, r, hr, -, hc, hd, hall⟩ :=
    exists_cornerChart o ht h isOpen_univ (mem_univ (c a))
  have hball : Metric.ball (0 : ℝ × ℝ) r ∈ 𝓝 0 := Metric.ball_mem_nhds 0 hr
  refine ⟨g, mem_of_superset hball fun q hq => (hall q hq).1,
    (hall 0 (Metric.mem_ball_self hr)).2.1, ?_, ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with u hu
    exact hc u (by simpa [Real.dist_eq] using hu)
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with v hv
    exact hd v (by simpa [Real.dist_eq] using hv)

/-- A linear change of the plane keeps or reverses orientations by the sign of its
determinant. -/
theorem preservesOrientationAt_comp_linear {g : ℝ × ℝ → F} {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0)
    (h : 0 < LinearMap.det L.toLinearMap ∧
        PreservesOrientationAt planeManifoldOrientation o g 0 ∨
      LinearMap.det L.toLinearMap < 0 ∧
        PreservesOrientationAt planeManifoldOrientation (-o) g 0) :
    PreservesOrientationAt planeManifoldOrientation o (g ∘ L) 0 := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) L 0 := L.differentiableAt.mdifferentiableAt
  have hg' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (L 0) := by rwa [map_zero]
  rcases h with ⟨hdet, hpos⟩ | ⟨hdet, hneg⟩
  · have hL : PreservesOrientationAt planeManifoldOrientation planeManifoldOrientation L 0 := by
      unfold PreservesOrientationAt differential
      rw [mfderiv_eq_fderiv, L.fderiv]
      exact (preservesOrientation_self_iff_det_pos _ planeOrientation).2 hdet
    exact PreservesOrientationAt.comp (by rwa [map_zero]) hL hg' hd
  · have hL : PreservesOrientationAt planeManifoldOrientation (-planeManifoldOrientation) L 0 := by
      unfold PreservesOrientationAt differential
      rw [mfderiv_eq_fderiv, L.fderiv]
      have hbij : Bijective L.toLinearMap := by
        have hu := (LinearMap.isUnit_iff_isUnit_det L.toLinearMap).2
          (isUnit_iff_ne_zero.2 hdet.ne)
        exact (Module.End.isUnit_iff _).1 hu
      refine (preservesOrientation_or_neg hbij planeOrientation planeOrientation).resolve_left
        fun h' => ?_
      rw [preservesOrientation_self_iff_det_pos] at h'
      linarith
    exact PreservesOrientationAt.comp
      (by rw [map_zero]; exact preservesOrientationAt_neg_left_iff.2 hneg) hL hg' hd

namespace IsCrossingGerm

variable {c d : SimpleClosedCurve (𝓡 2) F} {a b : ℝ} {g : ℝ × ℝ → F}

lemma mdifferentiableAt (hg : IsCrossingGerm c d a b g) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0 :=
  hg.smooth.self_of_nhds.mdifferentiableAt (by simp)

lemma apply_zero (hg : IsCrossingGerm c d a b g) : g 0 = c a := by
  have h := hg.fst_axis.self_of_nhds
  rw [add_zero] at h
  exact h

lemma positive_or_negative (hg : IsCrossingGerm c d a b g) :
    PreservesOrientationAt planeManifoldOrientation o g 0 ∨
      PreservesOrientationAt planeManifoldOrientation (-o) g 0 :=
  preservesOrientationAt_or_neg hg.bijective

/-- A germ is positive exactly if the second curve crosses to the positive side of the first. -/
theorem positive_iff (hg : IsCrossingGerm c d a b g) :
    PreservesOrientationAt planeManifoldOrientation o g 0 ↔
      c.IsPositiveSide o planeOrientation a (d.velocity b) := by
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0
  have key : ∀ (γ : SimpleClosedCurve (𝓡 2) F) (x : ℝ) (ι : ℝ → ℝ × ℝ) (v : ℝ × ℝ),
      HasDerivAt ι v 0 → ι 0 = 0 → (∀ᶠ u in 𝓝 0, g (ι u) = γ (x + u)) → γ.velocity x = D v := by
    intro γ x ι v hι h0 hev
    have hshift : HasDerivAt (fun s : ℝ => s - x) 1 x := (hasDerivAt_id' x).sub_const x
    have hev' : γ.toFun =ᶠ[𝓝 x] g ∘ ι ∘ fun s => s - x := by
      have ht : Tendsto (fun s : ℝ => s - x) (𝓝 x) (𝓝 0) :=
        (continuous_id.sub continuous_const).tendsto' _ _ (sub_self x)
      filter_upwards [ht.eventually hev] with s hs
      rw [comp_apply, comp_apply, hs, add_sub_cancel]
    have hd : HasDerivAt (ι ∘ fun s => s - x) v x := by
      simpa using hι.scomp_of_eq x hshift (sub_self x).symm
    have he : (ι ∘ fun s => s - x) x = 0 := by simp [h0]
    rw [SimpleClosedCurve.velocity, hev'.mfderiv_eq,
      mfderiv_comp x (by rw [he]; exact hg.mdifferentiableAt)
        hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv, he]
    show D ((1 : ℝ) • v) = D v
    rw [one_smul]
  have hD : D = c.frameLinear a (d.velocity b) := by
    have h₁ := key c a (fun u => (u, 0)) (1, 0)
      (HasDerivAt.prodMk (hasDerivAt_id' 0) (hasDerivAt_const 0 (0 : ℝ))) rfl hg.fst_axis
    have h₂ := key d b (fun u => (0, u)) (0, 1)
      (HasDerivAt.prodMk (hasDerivAt_const 0 (0 : ℝ)) (hasDerivAt_id' 0)) rfl hg.snd_axis
    refine ContinuousLinearMap.ext fun z => ?_
    rw [c.frameLinear_apply, h₁, h₂, ← map_smul, ← map_smul, ← map_add]
    simp
  unfold PreservesOrientationAt SimpleClosedCurve.IsPositiveSide
  rw [hg.apply_zero, show (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0).toLinearMap = D.toLinearMap from rfl,
    hD]
  rfl

/-- The germ read in the plane with the second axis reversed. -/
def reflect : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma reflect_apply (q : ℝ × ℝ) : reflect q = (q.1, -q.2) := by simp [reflect]

lemma det_reflect : LinearMap.det reflect.toLinearMap = -1 := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, reflect]

/-- A germ read in linear coordinates is smooth near the crossing. -/
lemma eventually_smooth_comp (hg : IsCrossingGerm c d a b g) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    ∀ᶠ q in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (g ∘ L) q :=
  ((L.continuous.tendsto' 0 0 (map_zero L)).eventually hg.smooth).mono fun q hq =>
    hq.comp q L.contDiff.contMDiff.contMDiffAt

/-- The reflected germ belongs to the second curve with its direction reversed. -/
lemma comp_reflect (hg : IsCrossingGerm c d a b g) {d' : SimpleClosedCurve (𝓡 2) F} {b' : ℝ}
    (hd : ∀ v, d' (b' + v) = d (b - v)) : IsCrossingGerm c d' a b' (g ∘ reflect) := by
  refine ⟨hg.eventually_smooth_comp _, ?_, ?_, ?_⟩
  · have h₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) reflect 0 :=
      reflect.differentiableAt.mdifferentiableAt
    rw [differential, mfderiv_comp (0 : ℝ × ℝ) (by rw [map_zero]; exact hg.mdifferentiableAt) h₁,
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, map_zero]
    exact hg.bijective.comp (by
      have : Involutive reflect := fun q => by simp [reflect_apply]
      exact this.bijective)
  · filter_upwards [hg.fst_axis] with u hu
    simpa [reflect_apply] using hu
  · filter_upwards [(continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hg.snd_axis] with v hv
    rw [comp_apply, reflect_apply, hd, sub_eq_add_neg]
    exact hv

end IsCrossingGerm

/-- The plane scaled by `k`. -/
def scaled (k : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ := k • ContinuousLinearMap.id ℝ (ℝ × ℝ)

/-- The plane turned by a quarter turn and scaled by `k`. -/
def turned (k : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  k • (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)

lemma scaled_apply (k : ℝ) (q : ℝ × ℝ) : scaled k q = (k * q.1, k * q.2) := by
  ext <;> simp [scaled]

lemma turned_apply (k : ℝ) (q : ℝ × ℝ) : turned k q = (k * q.2, -(k * q.1)) := by
  ext <;> simp [turned]

lemma det_scaled_pos {k : ℝ} (hk : k ≠ 0) : 0 < LinearMap.det (scaled k).toLinearMap := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, scaled_apply, mul_self_pos, hk]

lemma det_turned_pos {k : ℝ} (hk : k ≠ 0) : 0 < LinearMap.det (turned k).toLinearMap := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, turned_apply, mul_self_pos, hk]

/-- Every curve is the core of a positive band. -/
theorem exists_positive_band (o : ManifoldOrientation (𝓡 2) F) (c : SimpleClosedCurve (𝓡 2) F) :
    ∃ e w, IsBandOn (EuclideanSpace ℝ (Fin 2)) e w ∧ (∀ t, e (t, 0) = c t) ∧
      ∀ q ∈ strip w, PreservesOrientationAt planeManifoldOrientation o e q := by
  obtain ⟨e, he, hc, hpos⟩ := c.exists_band o planeOrientation
  exact ⟨e, 1, he.isBandOn one_pos, hc, fun q _ => hpos q⟩

/-- Every curve is the core of a positive band with a given positive germ. -/
theorem exists_band_germ {c : SimpleClosedCurve (𝓡 2) F} {g : ℝ × ℝ → F} {x₀ : ℝ}
    (hg : ∀ᶠ q in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g q)
    (hpos : PreservesOrientationAt planeManifoldOrientation o g 0)
    (haxis : ∀ᶠ u in 𝓝 0, g (u, 0) = c (x₀ + u)) :
    ∃ e w, IsBandOn (EuclideanSpace ℝ (Fin 2)) e w ∧ (∀ t, e (t, 0) = c t) ∧
      (∀ q ∈ strip w, PreservesOrientationAt planeManifoldOrientation o e q) ∧
      ∀ᶠ q in 𝓝 0, e (x₀ + q.1, q.2) = g q := by
  obtain ⟨e, w, he, hc, hp⟩ := exists_positive_band o c
  obtain ⟨e', w', he', hc', hp', hg', -⟩ :=
    he.exists_insert_germ hp hg hpos (haxis.mono fun u hu => hu.trans (hc _).symm) one_pos
  exact ⟨e', w', he', fun t => (hc' t).trans (hc t), hp', hg'⟩

lemma isParameterChange_affine {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) (x : ℝ) :
    SimpleClosedCurve.IsParameterChange fun t => x + τ * t where
  contDiff := by fun_prop
  deriv_ne_zero t := by
    rw [(((hasDerivAt_id' t).const_mul (τ : ℝ)).const_add x).deriv]
    rcases hτ with rfl | rfl <;> norm_num
  exists_shift := ⟨τ, hτ, fun t => by ring⟩

/-- A change of parameter of degree one sending `0` and `1/2` to two given parameters. -/
theorem exists_halfway_parameter {x δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ u, SimpleClosedCurve.IsParameterChange u ∧ (∀ t, u (t + 1) = u t + 1) ∧
      (∀ t, 0 < deriv u t) ∧ u 0 = x ∧ u (1 / 2) = x + δ := by
  set a := (δ - 1 / 2) * (π / 2) with ha
  have ha' : |a| < π / 4 := by
    rw [ha, abs_mul, abs_of_pos (show 0 < π / 2 by positivity)]
    have : |δ - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    nlinarith [pi_pos]
  set r := tan a with hr
  obtain ⟨ha₁, ha₂⟩ := abs_lt.1 ha'
  have har : arctan r = a := arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])
  have hr1 : |r| < 1 := by
    rw [abs_lt]
    constructor
    · rw [← tan_pi_div_four, ← tan_neg]
      exact tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) ha₁
    · rw [← tan_pi_div_four]
      exact tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) ha₂
  obtain ⟨hr₁, hr₂⟩ := abs_lt.1 hr1
  have hden : ∀ θ, 0 < 1 - r * cos θ := fun θ => by
    have : |r * cos θ| < 1 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg r) (abs_cos_le_one θ)) hr1
    linarith [(abs_lt.1 this).2]
  let v : ℝ → ℝ := fun t =>
    t + arctan (r * sin (2 * π * t) / (1 - r * cos (2 * π * t))) / π
  have hv : ContDiff ℝ ∞ v := by
    refine contDiff_id.add ((contDiff_arctan.comp (ContDiff.div ?_ ?_ fun t => (hden _).ne'))
      |>.div_const π) <;> fun_prop
  have hshift : ∀ t, v (t + 1) = v t + 1 := fun t => by
    simp only [v, show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, sin_add_two_pi,
      cos_add_two_pi]
    ring
  have hderiv : ∀ t, ∃ k, HasDerivAt v k t ∧ 0 < k := fun t => by
    have hθ : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have h : HasDerivAt v _ t := (hasDerivAt_id' t).add
      (((((hθ.sin).const_mul r).div ((hθ.cos.const_mul r).const_sub 1)
          (hden _).ne').arctan).div_const π)
    refine ⟨_, h, ?_⟩
    have hs := sin_sq_add_cos_sq (2 * π * t)
    have := (hden (2 * π * t)).ne'
    refine lt_of_lt_of_eq (b := (1 - r ^ 2) /
      ((1 - r * cos (2 * π * t)) ^ 2 + (r * sin (2 * π * t)) ^ 2)) (div_pos (by nlinarith)
        (by positivity [hden (2 * π * t)])) ?_
    simp only [Pi.div_apply]
    field_simp
    linear_combination (norm := ring_nf) r ^ 2 * hs
  have hq : ∀ s : ℝ, v (s / 4) = s / 4 +
      arctan (r * sin (π / 2 * s) / (1 - r * cos (π / 2 * s))) / π := fun s => by
    simp only [v, show 2 * π * (s / 4) = π / 2 * s by ring]
  have hd : ∀ t, HasDerivAt (fun t => x + (v (t - 1 / 4) - v (-1 / 4)))
      (Classical.choose (hderiv (t - 1 / 4))) t := fun t =>
    (((Classical.choose_spec (hderiv (t - 1 / 4))).1.comp_sub_const t (1 / 4)).sub_const
        _).const_add x
  refine ⟨fun t => x + (v (t - 1 / 4) - v (-1 / 4)),
    ⟨contDiff_const.add ((hv.comp (contDiff_id.sub contDiff_const)).sub contDiff_const), fun t =>
        ?_,
      1, .inl rfl, fun t => ?_⟩, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · rw [(hd t).deriv]; exact (Classical.choose_spec (hderiv (t - 1 / 4))).2.ne'
  · simp only [show t + 1 - 1 / 4 = t - 1 / 4 + 1 by ring, hshift]; push_cast; ring
  · simp only [show t + 1 - 1 / 4 = t - 1 / 4 + 1 by ring, hshift]; ring
  · rw [(hd t).deriv]; exact (Classical.choose_spec (hderiv (t - 1 / 4))).2
  · simp only [show (0 : ℝ) - 1 / 4 = -1 / 4 by ring]; ring
  · simp only [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by ring, hq]
    simp [har, neg_div, arctan_neg, ha]
    field_simp
    ring

/-- The angle of a real number, in `(-π, π]`. -/
def angleRed (y : ℝ) : ℝ := angle (Circle.exp y)

lemma angleRed_congr {y y' : ℝ} {k : ℤ} (h : y = y' + k * (2 * π)) : angleRed y = angleRed y' := by
  rw [angleRed, angleRed, Circle.exp_eq_exp.2 ⟨k, h⟩]

lemma angleRed_neg {y : ℝ} (h : cos y ≠ -1) : angleRed (-y) = -angleRed y := by
  have h₁ : angle (Circle.exp y) ≠ π := fun e => h <| by
    have := congrArg (fun z : Circle => (z : ℂ).re) (exp_angle (Circle.exp y))
    rw [e] at this
    simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using this.symm
  obtain ⟨h₂, h₃⟩ := angle_mem (Circle.exp y)
  rw [angleRed, angleRed, Circle.exp_neg]
  conv_lhs => rw [← exp_angle (Circle.exp y), ← Circle.exp_neg]
  exact angle_exp (by rw [abs_neg]; exact abs_lt.2 ⟨h₂, h₃.lt_of_ne h₁⟩)

lemma eventually_angleRed (k : ℤ) :
    ∀ᶠ y in 𝓝 (k * (2 * π) : ℝ), angleRed y = y - k * (2 * π) := by
  filter_upwards [Metric.ball_mem_nhds ((k : ℝ) * (2 * π)) pi_pos] with y hy
  rw [angleRed, show Circle.exp y = Circle.exp (y - k * (2 * π)) from
    Circle.exp_eq_exp.2 ⟨k, by ring⟩]
  exact angle_exp (by simpa [Real.dist_eq] using hy)

lemma angleRed_int (k : ℤ) : angleRed (k * (2 * π)) = 0 := by
  rw [(eventually_angleRed k).self_of_nhds, sub_self]

/-- A band in linear coordinates round a point of its core is smooth and positive. -/
theorem eventually_band_comp {e : ℝ × ℝ → F} {w : ℝ}
    (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w)
    (hpos : ∀ q ∈ strip w, PreservesOrientationAt planeManifoldOrientation o e q) {z v : ℝ × ℝ}
    (hz : z.2 = 0) {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hL : 0 < LinearMap.det L.toLinearMap) :
    ∀ᶠ u in 𝓝 v, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun u => e (z + L (u - v))) u ∧
      PreservesOrientationAt planeManifoldOrientation o (fun u => e (z + L (u - v))) u := by
  have hf : ContDiff ℝ ∞ fun u => z + L (u - v) :=
    contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have hd : ∀ u, HasFDerivAt (fun u => z + L (u - v)) L u := fun u => by
    simpa using (L.hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const v)).const_add z
  filter_upwards [hf.continuous.continuousAt.eventually ((isOpen_strip w).mem_nhds
    (show z + L (v - v) ∈ strip w by simpa [strip, hz] using he.pos))] with u hu
  refine ⟨(he.contMDiffAt _ hu).comp u hf.contMDiff.contMDiffAt,
    PreservesOrientationAt.comp (g := e) (f := fun u => z + L (u - v)) (hpos _ hu) ?_
    ((he.contMDiffAt _ hu).mdifferentiableAt (by simp))
    (hd u).differentiableAt.mdifferentiableAt⟩
  unfold PreservesOrientationAt differential
  rw [mfderiv_eq_fderiv, (hd u).fderiv]
  exact (preservesOrientation_self_iff_det_pos _ planeOrientation).2 hL

end Canon.QuantumCommutation

end
