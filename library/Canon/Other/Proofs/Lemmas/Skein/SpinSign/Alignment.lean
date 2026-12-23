import Canon.Other.Proofs.Lemmas.Analysis.VanishingRatio
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.LinkGerm
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.RootLift
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.TwoArcLink
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Alignment of two root charts

At a common point of a framed link the derivatives of the functions of two root charts differ by a
linear map of the plane, and near the point this map carries the direction of one function, or
along the link that of its derivative along the framing, to that of the other up to a factor
tending to one. The point may lie on the boundary of the manifold.
-/

noncomputable section

open Set Filter Module Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M]

/-- In the plane the image of a direction under a linear map has the direction of the image. -/
lemma direction_map_direction (T : ℂ →L[ℝ] ℂ) {z : ℂ} (hz : z ≠ 0) :
    direction (T (direction z : ℂ)) = direction (T z) := by
  conv_rhs => rw [← norm_mul_direction z, ← Complex.real_smul, map_smul, Complex.real_smul,
    direction_ofReal_mul (norm_pos_iff.2 hz)]

variable (I) in
/-- The part of a ball round the chart image of a point that lies in the range of the model. -/
def rangeBall (x : M) (r : ℝ) : Set E := range I ∩ Metric.ball (extChartAt I x x) r

lemma mem_rangeBall_self {x : M} {r : ℝ} (hr : 0 < r) : extChartAt I x x ∈ rangeBall I x r :=
  ⟨extChartAt_target_subset_range x (mem_extChartAt_target x), Metric.mem_ball_self hr⟩

lemma convex_rangeBall (x : M) (r : ℝ) : Convex ℝ (rangeBall I x r) :=
  I.convex_range.inter (convex_ball _ _)

lemma uniqueDiffOn_rangeBall (x : M) (r : ℝ) : UniqueDiffOn ℝ (rangeBall I x r) :=
  I.uniqueDiffOn.inter Metric.isOpen_ball

/-- A small chart ball lies in a given open set round its centre. -/
lemma exists_rangeBall_subset {x : M} {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ r > 0, rangeBall I x r ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U := by
  have h : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U ∈
      𝓝[range I] extChartAt I x x :=
    inter_mem (extChartAt_target_mem_nhdsWithin x)
      (mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds
        (by rwa [extChartAt_to_inv])))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 h
  exact ⟨r, hr, fun y hy => hball ⟨hy.2, hy.1⟩⟩

/-- Near the centre of a chart ball the chart sends points into it. -/
lemma eventually_mem_rangeBall {x : M} {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y in 𝓝 x, y ∈ (extChartAt I x).source ∧ extChartAt I x y ∈ rangeBall I x r := by
  filter_upwards [extChartAt_source_mem_nhds (I := I) x,
    (continuousAt_extChartAt (I := I) x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)]
    with y hy hy'
  exact ⟨hy, extChartAt_target_subset_range x ((extChartAt I x).map_source hy), hy'⟩

variable [IsManifold I ∞ M]

/-- A function smooth of class one on an open set is so in a chart ball inside it. -/
lemma contDiffOn_rangeBall {F : M → ℂ} {U : Set M} (hF : ContMDiffOn I 𝓘(ℝ, ℂ) 1 F U) {x : M}
    {r : ℝ} (hS : rangeBall I x r ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :
    ContDiffOn ℝ 1 (F ∘ (extChartAt I x).symm) (rangeBall I x r) :=
  (hF.comp (((contMDiffOn_extChartAt_symm (n := ∞) x).of_le (by simp)).mono fun _ h => (hS h).1)
    fun _ h => (hS h).2).contDiffOn

/-- The differential of a function is that of its form in a chart ball after that of the chart. -/
lemma differential_eq_fderivWithin_comp {F : M → ℂ} {U : Set M}
    (hF : ContMDiffOn I 𝓘(ℝ, ℂ) 1 F U) {x : M} {r : ℝ}
    (hS : rangeBall I x r ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) {y : M}
    (hy : y ∈ (extChartAt I x).source) (hyS : extChartAt I x y ∈ rangeBall I x r) :
    differential I 𝓘(ℝ, ℂ) F y =
      (fderivWithin ℝ (F ∘ (extChartAt I x).symm) (rangeBall I x r) (extChartAt I x y)).comp
        (differential I 𝓘(ℝ, E) (extChartAt I x) y) := by
  have hsrc : (extChartAt I x).source ∩ extChartAt I x ⁻¹' rangeBall I x r ∈ 𝓝 y := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy,
      (continuousAt_extChartAt' hy).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hyS.2)]
      with u hu hu'
    exact ⟨hu, extChartAt_target_subset_range x ((extChartAt I x).map_source hu), hu'⟩
  have hd := ((contDiffOn_rangeBall hF hS).differentiableOn one_ne_zero _
    hyS).hasFDerivWithinAt.hasMFDerivWithinAt
  have he : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I x) y
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y) :=
    (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])).hasMFDerivAt
  have h := ((hd.comp y
    (he.hasMFDerivWithinAt (s := (extChartAt I x).source ∩ extChartAt I x ⁻¹' rangeBall I x r))
    fun u hu => hu.2).hasMFDerivAt hsrc).congr_of_eventuallyEq (f₁ := F) <|
      eventually_of_mem hsrc fun u hu => by
        show F u = F ((extChartAt I x).symm (extChartAt I x u))
        rw [(extChartAt I x).left_inv hu.1]
  exact h.mfderiv

lemma surjective_differential_extChartAt {x y : M} (hy : y ∈ (extChartAt I x).source) :
    Function.Surjective (differential I 𝓘(ℝ, E) (extChartAt I x) y) :=
  (isInvertible_mfderiv_extChartAt hy).bijective.surjective

variable {L : FramedLink I M} {c c' : RootChart M}

/-- Off the link the squares of the roots are the direction of the function. -/
lemma IsRootChart.tendsto_root_sq [T2Space M] (hc : IsRootChart L c) {w : M} (hw : w ∈ c.domain)
    (hL : w ∉ L.image) : Tendsto (fun y => c.root y ^ 2) (𝓝 w) (𝓝 (c.root w ^ 2)) := by
  rw [hc.root_sq w hw hL]
  refine ((continuousAt_direction fun h => hL ((hc.fn_eq_zero_iff w hw).1 h)).comp
    (hc.contMDiffOn.continuousOn.continuousAt (c.domain.isOpen.mem_nhds hw))).congr' ?_
  filter_upwards [c.domain.isOpen.mem_nhds hw, (isClosed_image L).isOpen_compl.mem_nhds hL]
    with y hy hy' using (hc.root_sq y hy hy').symm

variable [T2Space M] (hE : finrank ℝ E = 3)
include hE

omit [T2Space M] in
/-- In a chart ball at a point of the link the derivative of the function of a root chart kills
exactly the line of the velocity of the link. -/
lemma IsRootChart.chart_derivative (hc : IsRootChart L c) {i : Fin L.numComponents} {t₀ : ℝ}
    {r : ℝ} (hr : 0 < r) (hS : rangeBall I (L.curve i t₀) r ⊆
      (extChartAt I (L.curve i t₀)).target ∩ (extChartAt I (L.curve i t₀)).symm ⁻¹' c.domain) :
    let e := extChartAt I (L.curve i t₀)
    let A := fderivWithin ℝ (c.fn ∘ e.symm) (rangeBall I (L.curve i t₀) r) (e (L.curve i t₀))
    c.slope I (L.curve i t₀) = A.comp (differential I 𝓘(ℝ, E) e (L.curve i t₀)) ∧
      Function.Surjective A ∧ A (deriv (e ∘ L.curve i) t₀) = 0 ∧
      deriv (e ∘ L.curve i) t₀ ≠ 0 ∧
      (∀ u, A u = 0 → ∃ a : ℝ, u = a • deriv (e ∘ L.curve i) t₀) ∧
      ∀ᶠ t in 𝓝 t₀, (c.fn ∘ e.symm) (e (L.curve i t)) = 0 := by
  intro e A
  set w := L.curve i t₀
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hw : w ∈ c.domain := by simpa [e] using (hS (mem_rangeBall_self hr)).2
  have hslope : c.slope I w = A.comp (differential I 𝓘(ℝ, E) e w) :=
    differential_eq_fderivWithin_comp hc.contMDiffOn hS (mem_extChartAt_source w)
      (mem_rangeBall_self hr)
  have hvel : differential I 𝓘(ℝ, E) e w (curveVelocity I (L.curve i) t₀) =
      deriv (e ∘ L.curve i) t₀ :=
    mfderiv_extChartAt_curveVelocity ((L.contMDiff_curve i t₀).mdifferentiableAt (by simp))
      (mem_extChartAt_source w)
  refine ⟨hslope, fun u => ?_, ?_, fun h => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hc.surjective w hw (curve_mem_image L i t₀) u
    exact ⟨_, by rwa [hslope] at hv⟩
  · rw [← hvel]
    exact (DFunLike.congr_fun hslope _).symm.trans (hc.slope_velocity hw)
  · rw [← hvel] at h
    exact L.curveVelocity_ne_zero i t₀
      ((injective_mfderiv_extChartAt (mem_extChartAt_source w)) (h.trans (map_zero _).symm))
  · obtain ⟨x, rfl⟩ := surjective_differential_extChartAt (mem_extChartAt_source (I := I) w) u
    have hx : x ∈ (c.slope I w).toLinearMap.ker :=
      LinearMap.mem_ker.2 ((DFunLike.congr_fun hslope x).trans hu)
    rw [hc.ker_slope hE hw] at hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨a, by rw [← ha, map_smul]; exact congrArg _ hvel⟩
  · filter_upwards [(L.continuous_curve i).continuousAt.eventually
      ((eventually_mem_rangeBall (I := I) hr).and (c.domain.isOpen.eventually_mem hw))]
      with t ht₀
    obtain ⟨⟨ht, -⟩, ht'⟩ := ht₀
    simp only [Function.comp_apply, e.left_inv ht]
    exact (hc.fn_eq_zero_iff _ ht').2 (curve_mem_image L i t)

/-- The derivatives of two root charts at a common point of the link differ by a linear
automorphism of the plane, and the squares of roots that lift it align the two charts there. -/
theorem IsRootChart.exists_aligned (hc : IsRootChart L c) (hc' : IsRootChart L c') {w : M}
    (hw : w ∈ c.domain) (hw' : w ∈ c'.domain) (hwL : w ∈ L.image) :
    ∃ T : ℂ →L[ℝ] ℂ, Function.Injective T ∧ c.slope I w = T.comp (c'.slope I w) ∧
      ∀ Q : C(Circle, Circle), (∀ b : Circle, Q b ^ 2 = direction (T ((b : ℂ) ^ 2))) →
        Tendsto (fun y => c.root y ^ 2 / Q (c'.root y) ^ 2) (𝓝 w) (𝓝 1) := by
  obtain ⟨i, t₀, rfl⟩ : ∃ i t, L.curve i t = w := FramedLink.mem_image.1 hwL
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  set w := L.curve i t₀
  obtain ⟨r, hr, hS⟩ := exists_rangeBall_subset (I := I)
    ((c.domain.isOpen.inter c'.domain.isOpen).mem_nhds ⟨hw, hw'⟩)
  set e := extChartAt I w
  set S := rangeBall I w r
  have hSc : S ⊆ e.target ∩ e.symm ⁻¹' c.domain := fun u hu => ⟨(hS hu).1, (hS hu).2.1⟩
  have hSc' : S ⊆ e.target ∩ e.symm ⁻¹' c'.domain := fun u hu => ⟨(hS hu).1, (hS hu).2.2⟩
  set f := c.fn ∘ e.symm
  set g := c'.fn ∘ e.symm
  set A := fderivWithin ℝ f S (e w)
  set B := fderivWithin ℝ g S (e w)
  obtain ⟨hsA, hA, hAv, hv, -, hf0⟩ := hc.chart_derivative hE hr hSc
  obtain ⟨hsB, hB, -, -, hker, hg0⟩ := hc'.chart_derivative hE hr hSc'
  set v := deriv (e ∘ L.curve i) t₀
  obtain ⟨R, hR⟩ := B.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hB)
  let T : ℂ →L[ℝ] ℂ := (A.toLinearMap ∘ₗ R).toContinuousLinearMap
  have hAB : A = T.comp B := ContinuousLinearMap.ext fun u => by
    have hk : B (u - R (B u)) = 0 := by
      rw [map_sub, show B (R (B u)) = B u from LinearMap.congr_fun hR (B u), sub_self]
    obtain ⟨a, ha⟩ := hker _ hk
    have : A (u - R (B u)) = 0 := by rw [ha, map_smul, hAv, smul_zero]
    rw [map_sub, sub_eq_zero] at this
    exact this
  have hT : Function.Injective T := by
    refine (LinearMap.injective_iff_surjective (f := T.toLinearMap)).2 fun u => ?_
    obtain ⟨x, hx⟩ := hA u
    exact ⟨B x, (DFunLike.congr_fun hAB x).symm.trans hx⟩
  have hslope : c.slope I w = T.comp (c'.slope I w) := ContinuousLinearMap.ext fun x =>
    (DFunLike.congr_fun hsA x).trans ((DFunLike.congr_fun hAB _).trans
      (congrArg T (DFunLike.congr_fun hsB x).symm))
  refine ⟨T, hT, hslope, fun Q hQ => ?_⟩
  -- the two ratios
  suffices h : Tendsto (fun y => c.root y ^ 2 / Q (c'.root y) ^ 2) (𝓝[L.image] w) (𝓝 1) ∧
      Tendsto (fun y => c.root y ^ 2 / Q (c'.root y) ^ 2) (𝓝[L.imageᶜ] w) (𝓝 1) by
    have := h.1.sup h.2
    rwa [← nhdsWithin_union, union_compl_self, nhdsWithin_univ] at this
  have hdir : ∀ {a b : ℂ}, b ≠ 0 → ∀ {y}, c.root y ^ 2 = direction a →
      c'.root y ^ 2 = direction b → a ≠ 0 →
      c.root y ^ 2 / Q (c'.root y) ^ 2 = direction (a / T b) := fun {a b} hb {y} h h' ha => by
    rw [h, hQ, ← Circle.coe_pow, h', direction_map_direction T hb,
      direction_div ha fun h0 => hb (hT (h0.trans (map_zero T).symm))]
  have hone : Tendsto direction (𝓝 (1 : ℂ)) (𝓝 1) := by
    simpa using (continuousAt_direction one_ne_zero).tendsto
  constructor
  · -- along the link
    have ha := hc.continuousAt_slope_band (i := i) hw
    have hb := hc'.continuousAt_slope_band (i := i) hw'
    have hAν := hc.slope_band_ne_zero hE (i := i) hw
    have hBν := hc'.slope_band_ne_zero hE (i := i) hw'
    have hA0 : c.slope I w (L.band i t₀).2 = T (c'.slope I w (L.band i t₀).2) :=
      DFunLike.congr_fun hslope (L.band i t₀).2
    rw [← map_curve_nhds, tendsto_map'_iff]
    have h : Tendsto (fun t => c.slope I (L.curve i t) (L.band i t).2 /
        T (c'.slope I (L.curve i t) (L.band i t).2)) (𝓝 t₀) (𝓝 1) := by
      have h := ha.tendsto.div ((T.continuous.tendsto _).comp hb.tendsto) (hA0 ▸ hAν)
      rwa [Function.comp_def, ← hA0, div_self hAν] at h
    refine (hone.comp h).congr' ?_
    filter_upwards [(L.continuous_curve i).continuousAt.eventually_mem
        (c.domain.isOpen.mem_nhds hw), (L.continuous_curve i).continuousAt.eventually_mem
        (c'.domain.isOpen.mem_nhds hw'), ha.eventually_ne hAν, hb.eventually_ne hBν]
      with t ht ht' h₃ h₄
    exact (hdir h₄ (hc.root_sq_framing _ (band_mem_support L i t) ht)
      (hc'.root_sq_framing _ (band_mem_support L i t) ht') h₃).symm
  · -- off the link
    have hto : Tendsto e (𝓝[L.imageᶜ] w) (𝓝[S ∩ {u | g u ≠ 0}] (e w)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt w).tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_mem_rangeBall (I := I) hr),
        nhdsWithin_le_nhds (c'.domain.isOpen.mem_nhds hw')] with y hy hyS hy'
      refine ⟨hyS.2, ?_⟩
      simp only [mem_ofPred_eq, g, Function.comp_apply]
      rw [e.left_inv hyS.1]
      exact fun h => hy ((hc'.fn_eq_zero_iff y hy').1 h)
    have hsd : ContDiffAt ℝ 1 (e ∘ L.curve i) t₀ :=
      ((contMDiffAt_extChartAt.comp t₀
        ((L.contMDiff_curve i t₀).of_le (by simp)))).contDiffAt
    have hcS : ∀ᶠ t in 𝓝 t₀, (e ∘ L.curve i) t ∈ S :=
      ((L.continuous_curve i).continuousAt.eventually (eventually_mem_rangeBall hr)).mono
        fun t ht => ht.2
    have h := (tendsto_div_of_eq_zero_curve (c := e ∘ L.curve i) rfl
      (hsd.hasStrictDerivAt one_ne_zero) hcS hv
      (isLittleO_sub_of_contDiffOn (contDiffOn_rangeBall hc.contMDiffOn hSc)
        (uniqueDiffOn_rangeBall w r) (convex_rangeBall w r) (mem_rangeBall_self hr))
      (isLittleO_sub_of_contDiffOn (contDiffOn_rangeBall hc'.contMDiffOn hSc')
        (uniqueDiffOn_rangeBall w r) (convex_rangeBall w r) (mem_rangeBall_self hr))
      hf0 hg0 hker hT hAB).comp hto
    refine (hone.comp h).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (c.domain.isOpen.mem_nhds hw),
      nhdsWithin_le_nhds (c'.domain.isOpen.mem_nhds hw'),
      nhdsWithin_le_nhds (extChartAt_source_mem_nhds (I := I) w)] with y hy hy₁ hy₂ hy₃
    show direction (c.fn (e.symm (e y)) / T (c'.fn (e.symm (e y)))) = _
    rw [e.left_inv hy₃]
    exact (hdir (fun h => hy ((hc'.fn_eq_zero_iff y hy₂).1 h)) (hc.root_sq y hy₁ hy)
      (hc'.root_sq y hy₂ hy) fun h => hy ((hc.fn_eq_zero_iff y hy₁).1 h)).symm

omit [T2Space M] in
/-- The linear map between two root charts varies continuously along the link: near a common
point its directions make acute angles with those of the map at the point. -/
theorem IsRootChart.eventually_re_pos (hc : IsRootChart L c) (hc' : IsRootChart L c') {w : M}
    (hw : w ∈ c.domain) (hw' : w ∈ c'.domain) (hwL : w ∈ L.image) {T₀ : ℂ →L[ℝ] ℂ}
    (hT₀ : Function.Injective T₀) (h₀ : c.slope I w = T₀.comp (c'.slope I w)) :
    ∀ᶠ y in 𝓝 w, ∀ T : ℂ →L[ℝ] ℂ, c.slope I y = T.comp (c'.slope I y) →
      ∀ u : ℂ, u ≠ 0 → T u ≠ 0 ∧ 0 < (T u / T₀ u).re := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨r, hr, hS⟩ := exists_rangeBall_subset (I := I)
    ((c.domain.isOpen.inter c'.domain.isOpen).mem_nhds ⟨hw, hw'⟩)
  set e := extChartAt I w
  set S := rangeBall I w r
  have hSc : S ⊆ e.target ∩ e.symm ⁻¹' c.domain := fun u hu => ⟨(hS hu).1, (hS hu).2.1⟩
  have hSc' : S ⊆ e.target ∩ e.symm ⁻¹' c'.domain := fun u hu => ⟨(hS hu).1, (hS hu).2.2⟩
  set a : M → E →L[ℝ] ℂ := fun y => fderivWithin ℝ (c.fn ∘ e.symm) S (e y)
  set b : M → E →L[ℝ] ℂ := fun y => fderivWithin ℝ (c'.fn ∘ e.symm) S (e y)
  -- an intertwining map intertwines the derivatives in the chart
  have hchart : ∀ y ∈ e.source, e y ∈ S → ∀ T : ℂ →L[ℝ] ℂ,
      c.slope I y = T.comp (c'.slope I y) → a y = T.comp (b y) := fun y hy hyS T h => by
    refine ContinuousLinearMap.ext fun u => ?_
    obtain ⟨u, rfl⟩ := surjective_differential_extChartAt hy u
    rw [RootChart.slope, RootChart.slope, differential_eq_fderivWithin_comp hc.contMDiffOn hSc hy
      hyS, differential_eq_fderivWithin_comp hc'.contMDiffOn hSc' hy hyS] at h
    exact DFunLike.congr_fun h u
  have hwa : a w = T₀.comp (b w) :=
    hchart w (mem_extChartAt_source w) (mem_rangeBall_self hr) T₀ h₀
  have hbw : Function.Surjective (b w) := fun u => by
    obtain ⟨v, hv⟩ := hc'.surjective w hw' hwL u
    rw [RootChart.slope, differential_eq_fderivWithin_comp hc'.contMDiffOn hSc'
      (mem_extChartAt_source w) (mem_rangeBall_self hr)] at hv
    exact ⟨_, hv⟩
  obtain ⟨R₀, hR₀⟩ := (b w).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hbw)
  let R : ℂ →L[ℝ] E := R₀.toContinuousLinearMap
  have hbR : (b w).comp R = .id ℝ ℂ :=
    ContinuousLinearMap.ext fun u => LinearMap.congr_fun hR₀ u
  have hcont : ∀ {d : RootChart M}, IsRootChart L d → S ⊆ e.target ∩ e.symm ⁻¹' d.domain →
      Tendsto (fun y => (fderivWithin ℝ (d.fn ∘ e.symm) S (e y)).comp R) (𝓝 w)
        (𝓝 ((fderivWithin ℝ (d.fn ∘ e.symm) S (e w)).comp R)) := fun {d} hd hSd =>
    (isBoundedBilinearMap_comp.continuous.tendsto _).comp
      ((((contDiffOn_rangeBall hd.contMDiffOn hSd).continuousOn_fderivWithin
        (uniqueDiffOn_rangeBall w r) le_rfl _ (mem_rangeBall_self hr)).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt w).tendsto,
            (eventually_mem_rangeBall hr).mono fun y hy => hy.2⟩)).prodMk_nhds tendsto_const_nhds)
  have ha : Tendsto (fun y => (a y).comp R) (𝓝 w) (𝓝 T₀) := by
    have := hcont hc hSc
    rwa [show fderivWithin ℝ (c.fn ∘ e.symm) S (e w) = T₀.comp (b w) from hwa,
      ContinuousLinearMap.comp_assoc, hbR, ContinuousLinearMap.comp_id] at this
  have hb : Tendsto (fun y => (b y).comp R) (𝓝 w) (𝓝 (.id ℝ ℂ)) := hbR ▸ hcont hc' hSc'
  obtain ⟨K, hK, hanti⟩ := T₀.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hT₀)
  -- the bound on the distance of the two linear maps
  have hd : Tendsto (fun y => (‖(a y).comp R - T₀‖ + ‖(b y).comp R - .id ℝ ℂ‖ * ‖T₀‖) *
      (1 - ‖(b y).comp R - .id ℝ ℂ‖)⁻¹ * K) (𝓝 w) (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.1 ha
    have h2 := tendsto_iff_norm_sub_tendsto_zero.1 hb
    simpa using ((h1.add (h2.mul_const ‖T₀‖)).mul
      ((tendsto_const_nhds.sub h2).inv₀ (by norm_num))).mul_const (K : ℝ)
  filter_upwards [eventually_mem_rangeBall (I := I) (x := w) hr,
    hd.eventually (gt_mem_nhds zero_lt_one),
    (tendsto_iff_norm_sub_tendsto_zero.1 hb).eventually (gt_mem_nhds zero_lt_one)]
    with y hy hsmall hlt T h u hu
  set p := ‖(a y).comp R - T₀‖
  set q := ‖(b y).comp R - ContinuousLinearMap.id ℝ ℂ‖
  have heq : T - T₀ = ((a y).comp R - T₀) - T.comp ((b y).comp R - .id ℝ ℂ) := by
    rw [hchart y hy.1 hy.2 T h, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.comp_assoc]
    abel
  have hdist : ‖T - T₀‖ * (1 - q) ≤ p + q * ‖T₀‖ := by
    have h1 : ‖T - T₀‖ ≤ p + ‖T‖ * q := by
      rw [heq]
      exact (norm_sub_le _ _).trans (add_le_add_right (ContinuousLinearMap.opNorm_comp_le _ _) _)
    have h2 : ‖T‖ ≤ ‖T - T₀‖ + ‖T₀‖ := norm_le_norm_sub_add T T₀
    nlinarith [norm_nonneg ((b y).comp R - ContinuousLinearMap.id ℝ ℂ)]
  have hK' : ‖u‖ ≤ K * ‖T₀ u‖ := by simpa [dist_zero_right] using hanti.le_mul_dist u 0
  have hclose : ‖T u - T₀ u‖ < ‖T₀ u‖ := by
    have hT0u : 0 < ‖T₀ u‖ := norm_pos_iff.2 fun h0 => hu (hT₀ (h0.trans (map_zero _).symm))
    have hdle : ‖T - T₀‖ ≤ (p + q * ‖T₀‖) * (1 - q)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (sub_pos.2 hlt)]
      exact hdist
    calc ‖T u - T₀ u‖ ≤ ‖T - T₀‖ * ‖u‖ := (T - T₀).le_opNorm u
      _ ≤ (p + q * ‖T₀‖) * (1 - q)⁻¹ * (K * ‖T₀ u‖) :=
        mul_le_mul hdle hK' (norm_nonneg u) (le_trans (norm_nonneg _) hdle)
      _ = (p + q * ‖T₀‖) * (1 - q)⁻¹ * K * ‖T₀ u‖ := by ring
      _ < ‖T₀ u‖ := mul_lt_of_lt_one_left hT0u hsmall
  have h0 : T₀ u ≠ 0 := fun h0 => hu (hT₀ (h0.trans (map_zero _).symm))
  refine ⟨fun h1 => by simp [h1] at hclose, ?_⟩
  have h1 : ‖T u / T₀ u - 1‖ < 1 := by
    rw [div_sub_one h0, norm_div, div_lt_one (norm_pos_iff.2 h0)]
    exact hclose
  have := Complex.abs_re_le_norm (T u / T₀ u - 1)
  rw [Complex.sub_re, Complex.one_re] at this
  linarith [abs_le.1 this]

end Canon.Skein
