import Canon.Published2.RiemannSurface.Harmonic
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Tests for harmonic and subharmonic functions on a Riemann surface

Harmonicity is the same in every chart, and on the plane it is Mathlib's.  The real part of a
holomorphic function and `log |f|` off the zeros of `f` are harmonic.  A continuous function that is
at most its average over small circles is subharmonic; so are harmonic functions and `|f|`, and the
maximum principle holds.  The function `|z|²` is subharmonic and not harmonic, and `-|z|²` is not
subharmonic.
-/

noncomputable section

namespace Published2.RiemannSurface.Sanity

open Set InnerProductSpace TopologicalSpace Filter Topology Metric Complex Real
open scoped Manifold ContDiff

/-- On the plane the harmonic functions are Mathlib's. -/
theorem isHarmonicOn_iff_harmonicOnNhd {u : ℂ → ℝ} {S : Set ℂ} :
    IsHarmonicOn u S ↔ HarmonicOnNhd u S := Iff.rfl

/-- A harmonic function stays harmonic after a holomorphic change of the variable. -/
theorem harmonicAt_comp {u : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ} (hu : HarmonicAt u (g z))
    (hg : AnalyticAt ℂ g z) : HarmonicAt (u ∘ g) z := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hu.eventually
  obtain ⟨F, hF, hFu⟩ :=
    HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (f := u) (z := g z) (R := r) hb
  have h1 : AnalyticAt ℂ (F ∘ g) z := (hF (g z) (mem_ball_self hr)).comp hg
  refine (harmonicAt_congr_nhds ?_).1 h1.harmonicAt_re
  filter_upwards [hg.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)] with w hw
  exact hFu hw

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Harmonicity does not depend on the chart. -/
theorem harmonicAt_chart {u : X → ℝ} {x : X} {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) (h : HarmonicAt (u ∘ e.symm) (e x)) :
    HarmonicAt (u ∘ e'.symm) (e' x) := by
  have h1 : AnalyticAt ℂ (e ∘ e'.symm) (e' x) := by
    have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (e ∘ e'.symm) (e' x) := by
      refine ContMDiffAt.comp (e' x) (I' := 𝓘(ℂ)) ?_
        (contMDiffAt_symm_of_mem_maximalAtlas he' (e'.map_source hx'))
      rw [e'.left_inv hx']
      exact contMDiffAt_of_mem_maximalAtlas he hx
    exact h2.contDiffAt.analyticAt
  have h2 : HarmonicAt ((u ∘ e.symm) ∘ (e ∘ e'.symm)) (e' x) := by
    refine harmonicAt_comp ?_ h1
    simpa [e'.left_inv hx'] using h
  refine (harmonicAt_congr_nhds ?_).1 h2
  have : ∀ᶠ z in 𝓝 (e' x), e'.symm z ∈ e.source := by
    refine (e'.continuousAt_symm (e'.map_source hx')).preimage_mem_nhds (e.open_source.mem_nhds ?_)
    rwa [e'.left_inv hx']
  filter_upwards [this] with z hz
  simp [e.left_inv hz]

variable [RiemannSurface X]

/-- A harmonic function is harmonic in every chart, at every point. -/
theorem harmonicAt_symm {u : X → ℝ} {S : Set X} (hu : IsHarmonicOn u S) (x : X) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) (hzS : (chartAt ℂ x).symm z ∈ S) :
    HarmonicAt (u ∘ (chartAt ℂ x).symm) z := by
  have := harmonicAt_chart (IsManifold.chart_mem_maximalAtlas _)
    (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ _) ((chartAt ℂ x).map_target hz)
    (hu _ hzS)
  rwa [(chartAt ℂ x).right_inv hz] at this

/-- A continuous function on a circle that is at most `M`, with average at least `M`, is `M`. -/
theorem eq_of_le_circleAverage {f : ℂ → ℝ} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (sphere c r)) (hle : ∀ z ∈ sphere c r, f z ≤ M)
    (h : M ≤ circleAverage f c r) {z : ℂ} (hz : z ∈ sphere c r) : f z = M := by
  refine le_antisymm (hle z hz) (not_lt.1 fun hlt => h.not_gt ?_)
  rw [← _root_.abs_of_pos hr, ← image_circleMap_Ioc] at hz
  obtain ⟨θ, hθ, rfl⟩ := hz
  have h1 : ∫ t in 0..2 * π, f (circleMap c r t) < ∫ _ in 0..2 * π, M :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.two_pi_pos
      (hf.comp (continuous_circleMap _ _).continuousOn fun t _ => circleMap_mem_sphere _ hr.le _)
      continuousOn_const (fun t _ => hle _ (circleMap_mem_sphere _ hr.le _))
      ⟨θ, Ioc_subset_Icc_self hθ, hlt⟩
  rw [circleAverage_def, smul_eq_mul, inv_mul_lt_iff₀ Real.two_pi_pos]
  simpa using h1

/-- A continuous function whose value at each point is at most its average over the small circles
around it is subharmonic. -/
theorem isSubharmonicOn_of_le_circleAverage {u : X → ℝ} {U : Opens X} (hu : ContinuousOn u U)
    (hle : ∀ x ∈ U, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      u x ≤ circleAverage (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) r) : IsSubharmonicOn u U := by
  refine ⟨hu, fun V hV hVc hK hVU hfr h hh hha hb => ?_⟩
  by_contra! hcon
  obtain ⟨x₀, hx₀, hlt⟩ := hcon
  have hw : ContinuousOn (fun x => u x - h x) (closure V) := (hu.mono hVU).sub hh
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩ hw
  set M := u p - h p with hM
  have hM0 : 0 < M := (sub_pos.2 hlt).trans_le (hmax (subset_closure hx₀))
  have hnear : ∀ q ∈ V, u q - h q = M → ∀ᶠ x in 𝓝 q, u x - h x = M := fun q hq hqM => by
    set φ := chartAt ℂ q
    have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' V) := φ.isOpen_inter_preimage_symm hV
    have hqO : φ q ∈ φ.target ∩ φ.symm ⁻¹' V :=
      ⟨mem_chart_target ℂ q, by rwa [mem_preimage, φ.left_inv (mem_chart_source ℂ q)]⟩
    obtain ⟨r₁, hr₁, hb⟩ := Metric.isOpen_iff.1 hO _ hqO
    obtain ⟨r₂, hr₂, hle'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hle q (hVU (subset_closure hq)))
    have hcu : ContinuousOn (u ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' V) :=
      hu.comp (φ.continuousOn_symm.mono inter_subset_left) fun z hz => hVU (subset_closure hz.2)
    have hhz : ∀ z ∈ φ.target ∩ φ.symm ⁻¹' V, HarmonicAt (h ∘ φ.symm) z := fun z hz =>
      harmonicAt_symm hha q hz.1 hz.2
    have hball : ∀ z ∈ ball (φ q) (min r₁ r₂), u (φ.symm z) - h (φ.symm z) = M := fun z hz => by
      rcases eq_or_ne z (φ q) with rfl | hne
      · rwa [φ.left_inv (mem_chart_source ℂ q)]
      · have hr0 : 0 < dist z (φ q) := dist_pos.2 hne
        have hr1 : dist z (φ q) < r₁ := (mem_ball.1 hz).trans_le (min_le_left _ _)
        have hr2 : dist z (φ q) < r₂ := (mem_ball.1 hz).trans_le (min_le_right _ _)
        have hcl : closedBall (φ q) (dist z (φ q)) ⊆ φ.target ∩ φ.symm ⁻¹' V :=
          (closedBall_subset_ball hr1).trans hb
        have hsp := sphere_subset_closedBall.trans hcl
        have hha' : HarmonicOnNhd (h ∘ φ.symm) (closedBall (φ q) |dist z (φ q)|) := by
          rw [abs_of_pos hr0]
          exact fun z hz => hhz z (hcl hz)
        refine eq_of_le_circleAverage (f := u ∘ φ.symm - h ∘ φ.symm) hr0
          ((hcu.mono hsp).sub (hha'.continuousOn.mono ?_)) (fun y hy => ?_) ?_ (mem_sphere.2 rfl)
        · rw [abs_of_pos hr0]
          exact sphere_subset_closedBall
        · exact hmax (subset_closure (hsp hy).2)
        · have h1 : u q ≤ circleAverage (u ∘ φ.symm) (φ q) (dist z (φ q)) := hle' ⟨hr0, hr2⟩
          have h2 : circleAverage (h ∘ φ.symm) (φ q) (dist z (φ q)) = h q :=
            hha'.circleAverage_eq.trans (congrArg h (φ.left_inv (mem_chart_source ℂ q)))
          rw [circleAverage_sub ((hcu.mono hsp).circleIntegrable hr0.le)
            ((hha'.continuousOn.mono (by rw [abs_of_pos hr0]; exact
              sphere_subset_closedBall)).circleIntegrable hr0.le), h2, ← hqM]
          exact sub_le_sub_right h1 _
    have hpre := (φ.continuousAt (mem_chart_source ℂ q)).preimage_mem_nhds
      (ball_mem_nhds (φ q) (lt_min hr₁ hr₂))
    filter_upwards [hpre, φ.open_source.mem_nhds (mem_chart_source ℂ q)] with x hx hxs
    have := hball (φ x) hx
    rwa [φ.left_inv hxs] at this
  have hfront : ∀ x ∈ frontier V, u x - h x ≤ 0 := fun x hx => sub_nonpos.2 (hb x hx)
  have hpV : p ∈ V := by
    by_contra hpV
    exact (hfront p ⟨hp, fun hi => hpV (interior_subset hi)⟩).not_gt hM0
  have hA : IsOpen {x | x ∈ V ∧ u x - h x = M} := isOpen_iff_mem_nhds.2 fun x hx =>
    inter_mem (hV.mem_nhds hx.1) (hnear x hx.1 hx.2)
  have hB : IsOpen (V ∩ (fun x => u x - h x) ⁻¹' {M}ᶜ) :=
    (hw.mono subset_closure).isOpen_inter_preimage hV isOpen_compl_singleton
  have hVA : V ⊆ {x | x ∈ V ∧ u x - h x = M} :=
    hVc.isPreconnected.subset_left_of_subset_union hA hB
      (disjoint_left.2 fun x hx hx' => hx'.2 hx.2)
      (fun x hx => (em (u x - h x = M)).imp (And.intro hx) (And.intro hx)) ⟨p, hpV, hpV, rfl⟩
  obtain ⟨q, hq⟩ := hfr
  have hqM : u q - h q = M := EqOn.of_subset_closure (f := fun x => u x - h x) (g := fun _ => M)
    (fun x hx => (hVA hx).2) hw continuousOn_const subset_closure le_rfl hq.1
  exact (hqM ▸ hfront q hq).not_gt hM0

omit [RiemannSurface X] in
/-- Small discs of a chart lie in a given open set. -/
theorem eventually_closedBall_subset {U : Opens X} {x : X} (hx : x ∈ U) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    0 < r ∧ closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' U := by
  have hO := (chartAt ℂ x).isOpen_inter_preimage_symm U.isOpen
  obtain ⟨r₁, hr₁, hb⟩ := Metric.isOpen_iff.1 hO (chartAt ℂ x x)
    ⟨mem_chart_target ℂ x, by rwa [mem_preimage, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]⟩
  filter_upwards [Ioo_mem_nhdsGT hr₁] with r hr
  exact ⟨hr.1, (closedBall_subset_ball hr.2).trans hb⟩

/-- Harmonic functions are subharmonic. -/
theorem isSubharmonicOn_of_isHarmonicOn {u : X → ℝ} {U : Opens X} (hu : IsHarmonicOn u U) :
    IsSubharmonicOn u U := by
  refine isSubharmonicOn_of_le_circleAverage (fun x hx => ?_) fun x hx => ?_
  · have h1 := (hu x hx).1.continuousAt.comp ((chartAt ℂ x).continuousAt (mem_chart_source ℂ x))
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
    simp [(chartAt ℂ x).left_inv hy]
  · filter_upwards [eventually_closedBall_subset hx] with r hr
    have : HarmonicOnNhd (u ∘ (chartAt ℂ x).symm) (closedBall (chartAt ℂ x x) |r|) := fun z hz => by
      rw [abs_of_pos hr.1] at hz
      exact harmonicAt_symm hu x (hr.2 hz).1 (hr.2 hz).2
    rw [this.circleAverage_eq, Function.comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]

/-- A holomorphic function is analytic in the charts. -/
theorem analyticOnNhd_comp_symm {f : X → ℂ} {U : Opens X} (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U)
    (x : X) : AnalyticOnNhd ℂ (f ∘ (chartAt ℂ x).symm)
      ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' U) := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_)
    ((chartAt ℂ x).isOpen_inter_preimage_symm U.isOpen)
  have h1 := (hf _ hz.2).mdifferentiableAt (U.isOpen.mem_nhds hz.2)
  have h2 := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x) hz.1
  exact (h1.comp z h2).differentiableAt.differentiableWithinAt

/-- The real part of a holomorphic function is harmonic. -/
theorem isHarmonicOn_re {f : X → ℂ} {U : Opens X} (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) :
    IsHarmonicOn (fun x => (f x).re) U := fun x hx =>
  (analyticOnNhd_comp_symm hf x _ ⟨mem_chart_target ℂ x, by
    rwa [mem_preimage, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]⟩).harmonicAt_re

/-- The logarithm of the absolute value of a holomorphic function without zeros is harmonic. -/
theorem isHarmonicOn_log_norm {f : X → ℂ} {U : Opens X} (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U)
    (h0 : ∀ x ∈ U, f x ≠ 0) : IsHarmonicOn (fun x => Real.log ‖f x‖) U := fun x hx =>
  (analyticOnNhd_comp_symm hf x _ ⟨mem_chart_target ℂ x, by
    rwa [mem_preimage, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]⟩).harmonicAt_log_norm (by
      simpa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using h0 x hx)

/-- The function `log |z|` is harmonic on the plane without `0`. -/
theorem isHarmonicOn_log_norm_plane : IsHarmonicOn (fun z : ℂ => Real.log ‖z‖) {0}ᶜ :=
  isHarmonicOn_log_norm (X := ℂ) (U := ⟨{0}ᶜ, isOpen_compl_singleton⟩) mdifferentiableOn_id
    fun _ hz => hz

/-- The absolute value of a holomorphic function is subharmonic. -/
theorem isSubharmonicOn_norm {f : X → ℂ} {U : Opens X} (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) :
    IsSubharmonicOn (fun x => ‖f x‖) U := by
  refine isSubharmonicOn_of_le_circleAverage hf.continuousOn.norm fun x hx => ?_
  filter_upwards [eventually_closedBall_subset hx] with r hr
  have h1 : HarmonicOnNhd (f ∘ (chartAt ℂ x).symm) (closedBall (chartAt ℂ x x) |r|) := by
    intro z hz
    rw [abs_of_pos hr.1] at hz
    exact (analyticOnNhd_comp_symm hf x z (hr.2 hz)).harmonicAt
  have h2 := h1.circleAverage_eq
  rw [Function.comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at h2
  rw [← h2, circleAverage_def, circleAverage_def, norm_smul, Real.norm_of_nonneg (by positivity),
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le) (by positivity)

/-- The larger of two subharmonic functions is subharmonic. -/
theorem isSubharmonicOn_max {u v : X → ℝ} {U : Opens X} (hu : IsSubharmonicOn u U)
    (hv : IsSubharmonicOn v U) : IsSubharmonicOn (fun x => max (u x) (v x)) U :=
  ⟨ContinuousOn.sup hu.1 hv.1, fun V hV hc hK hVU hf h hh hha hb x hx => max_le
    (hu.2 V hV hc hK hVU hf h hh hha (fun y hy => (le_max_left _ _).trans (hb y hy)) x hx)
    (hv.2 V hV hc hK hVU hf h hh hha (fun y hy => (le_max_right _ _).trans (hb y hy)) x hx)⟩

/-- **The maximum principle.** A subharmonic function that is at most `M` on the boundary of a
relatively compact domain is at most `M` inside. -/
theorem le_of_frontier_le {u : X → ℝ} {U : Opens X} (hu : IsSubharmonicOn u U) {V : Set X}
    (hV : IsOpen V) (hc : IsConnected V) (hK : IsCompact (closure V)) (hVU : closure V ⊆ U)
    (hf : (frontier V).Nonempty) {M : ℝ} (hM : ∀ x ∈ frontier V, u x ≤ M) {x : X} (hx : x ∈ V) :
    u x ≤ M :=
  hu.2 V hV hc hK hVU hf (fun _ => M) continuousOn_const (fun _ _ => harmonicAt_const M) hM x hx

/-- The function `|z|²` of the plane is subharmonic. -/
theorem isSubharmonicOn_sq : IsSubharmonicOn (fun z : ℂ => ‖z‖ ^ 2) ⊤ := by
  have := isSubharmonicOn_norm (X := ℂ) (f := fun z => z ^ 2) (U := ⊤)
    (mdifferentiableOn_iff_differentiableOn.2 (differentiable_id.pow 2).differentiableOn)
  simpa only [norm_pow] using this

/-- The function `|z|²` is not harmonic at `0`: its average over a circle about `0` is not `0`. -/
theorem not_isHarmonicOn_sq : ¬ IsHarmonicOn (fun z : ℂ => ‖z‖ ^ 2) {0} := fun h => by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h 0 rfl).eventually
  have h1 : HarmonicOnNhd (fun z : ℂ => ‖z‖ ^ 2) (closedBall 0 |r / 2|) := fun z hz => by
    rw [abs_of_pos (half_pos hr)] at hz
    exact hb z (closedBall_subset_ball (half_lt_self hr) hz)
  have h2 := circleAverage_const_on_circle (f := fun z : ℂ => ‖z‖ ^ 2) (c := 0) (R := r / 2)
    (a := (r / 2) ^ 2) fun z hz => by
      rw [mem_sphere_zero_iff_norm, abs_of_pos (half_pos hr)] at hz
      rw [hz]
  rw [h1.circleAverage_eq] at h2
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
  exact (pow_pos (half_pos hr) 2).ne h2

/-- The function `-|z|²` is not subharmonic: it is `-1` on the unit circle and `0` at the centre. -/
theorem not_isSubharmonicOn_neg_sq : ¬ IsSubharmonicOn (fun z : ℂ => -‖z‖ ^ 2) ⊤ := fun h => by
  have h1 := le_of_frontier_le h (V := ball 0 1) (M := -1) isOpen_ball
    ((convex_ball _ _).isConnected ⟨0, mem_ball_self one_pos⟩)
    (by rw [closure_ball _ one_ne_zero]; exact isCompact_closedBall _ _) (subset_univ _)
    (by rw [frontier_ball _ one_ne_zero]; exact ⟨1, by simp⟩)
    (fun z hz => by rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz; simp [hz])
    (mem_ball_self one_pos)
  norm_num at h1

open Canon.Models.RiemannSphereOnePoint in
attribute [local instance] sphereChartedSpace in
/-- On the compact Riemann sphere the constants are subharmonic. -/
theorem isSubharmonicOn_const_sphere (c : ℝ) : @IsSubharmonicOn (OnePoint ℂ) _ _
    sphere_riemannSurface (fun _ => c) ⊤ :=
  @isSubharmonicOn_of_isHarmonicOn (OnePoint ℂ) _ _ sphere_riemannSurface _ _
    fun _ _ => harmonicAt_const c

end Published2.RiemannSurface.Sanity

end
