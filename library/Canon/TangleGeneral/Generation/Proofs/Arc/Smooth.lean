import Canon.TangleGeneral.Generation.Proofs.Arc.Parameter
import Canon.TangleGeneral.Generation.Proofs.Arc.Coordinate
import Canon.TangleGeneral.Generation.Proofs.OpenCurve
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The parametrisation of a member which is one arc is smooth

When the centres of a family of arcs are nondegenerate extrema, the points with a given parameter
have as height the profile of the parameter between the extremum and the edge of the last span,
and depend smoothly on the parameter and the member, with velocity a positive multiple of the
unit tangent vector. At the centres this is the Morse lemma with parameters.

## Main definitions

* `TangleGeneral.Generation.sideSign`: `1` for minima and `-1` for maxima.
* `TangleGeneral.Generation.IsCentredArc.point`: the point of a parameter.

## Main results

* `TangleGeneral.Generation.IsCentredArc.point_last`: its height.
* `TangleGeneral.Generation.IsCentredArc.contDiff_pointMap`: it is smooth.
* `TangleGeneral.Generation.IsCentredArc.velocity_point`: its velocity.
-/

open Set Filter Metric Function HigherBord HigherTangle
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ}

/-- `1` for arcs to the upper edge and `-1` for those to the lower edge. -/
def sideSign (up : Bool) : ℝ :=
  if up then 1 else -1

/-- It does not vanish. -/
theorem sideSign_ne_zero (up : Bool) : sideSign up ≠ 0 := by cases up <;> norm_num [sideSign]

namespace IsCentredArc

variable {σ : MarkedSimplex kk l} {c : ∀ i, Fin (kk i)} {z : ExtSimplex l → Fin (k + 1) → ℝ}
  (h : IsCentredArc σ c z)

/-- **The point of a parameter.** -/
def point (s : ExtSimplex l) (v : ℝ) : Fin (k + 1) → ℝ :=
  (h.exists_homeomorph.choose.symm (s, v)).1.2.1

/-- It is a point of the member. -/
theorem point_mem (s : ExtSimplex l) (v : ℝ) :
    ((0 : Fin 0 → ℝ), h.point s v, s) ∈ σ.M := by
  have e : (h.exists_homeomorph.choose.symm (s, v)).1.2.2 = s := by
    have e₀ := h.exists_homeomorph.choose_spec (h.exists_homeomorph.choose.symm (s, v))
    rw [Homeomorph.apply_symm_apply] at e₀
    exact (congrArg Prod.fst e₀).symm
  have hm := (h.exists_homeomorph.choose.symm (s, v)).2
  convert hm using 1
  exact Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl e.symm)

/-- The point as a point of the family. -/
def memberAt (s : ExtSimplex l) (v : ℝ) : σ.M :=
  ⟨_, h.point_mem s v⟩

/-- It is the point which the homeomorphism gives. -/
theorem memberAt_eq (s : ExtSimplex l) (v : ℝ) :
    h.memberAt s v = h.exists_homeomorph.choose.symm (s, v) := by
  have e₀ := h.exists_homeomorph.choose_spec (h.exists_homeomorph.choose.symm (s, v))
  rw [Homeomorph.apply_symm_apply] at e₀
  exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (congrArg Prod.fst e₀)))

/-- Its parameter is the given one. -/
theorem arcParam_memberAt (s : ExtSimplex l) (v : ℝ) : arcParam σ z (h.memberAt s v) = v := by
  rw [h.memberAt_eq]
  have e₀ := h.exists_homeomorph.choose_spec (h.exists_homeomorph.choose.symm (s, v))
  rw [Homeomorph.apply_symm_apply] at e₀
  exact (congrArg Prod.snd e₀).symm

/-- Every point is the point of its parameter. -/
theorem memberAt_arcParam (x : σ.M) : h.memberAt x.1.2.2 (arcParam σ z x) = x := by
  rw [h.memberAt_eq, ← h.exists_homeomorph.choose_spec x, Homeomorph.symm_apply_apply]

/-- The points move continuously. -/
theorem continuous_memberAt : Continuous fun q : ExtSimplex l × ℝ => h.memberAt q.1 q.2 :=
  h.exists_homeomorph.choose.symm.continuous.congr fun q => (h.memberAt_eq q.1 q.2).symm

/-- The points are continuous in the parameters. -/
theorem continuous_point : Continuous fun q : ExtSimplex l × ℝ => h.point q.1 q.2 :=
  ((continuous_fst.comp continuous_snd).comp continuous_subtype_val).comp
    h.exists_homeomorph.choose.symm.continuous

/-- The centre has parameter `0`. -/
theorem point_zero (s : ExtSimplex l) : h.point s 0 = z s := by
  have hh := (h.horizontal_iff ((0 : Fin 0 → ℝ), z s, s)).2 rfl
  have h0 : arcParam σ z ⟨_, hh.1⟩ = 0 := by
    rw [arcParam, signedLevel, (tangentRise_eq_zero_iff σ ⟨_, hh.1⟩).2 hh.2, Real.sign_zero,
      zero_mul, signedRoot_zero]
  have := h.memberAt_arcParam ⟨_, hh.1⟩
  rw [h0] at this
  exact congrArg (fun x : σ.M => x.1.2.1) this

/-- The absolute value of the level of a point is the profile of its parameter. -/
theorem abs_level_point (s : ExtSimplex l) (v : ℝ) :
    |level ((σ.I (Fin.last k)).a 0 s) (z s (Fin.last k))
      ((σ.I (Fin.last k)).b (Fin.last _) s) (h.point s v (Fin.last k))| = profile v := by
  have e := h.abs_signedLevel (h.memberAt s v)
  rw [← h.signedProfile_arcParam, h.arcParam_memberAt, signedProfile, abs_div, abs_mul, abs_abs,
    abs_mul_abs_self, abs_of_pos (by positivity : (0 : ℝ) < 1 + v ^ 2), ← sq] at e
  exact e.symm

variable {up : Bool} (hnd : ∀ s γ, IsCurveAt σ.M ((0 : Fin 0 → ℝ), z s, s) γ →
  0 < sideSign up * heightDeriv γ 2)
include hnd

/-- Near the centre the height is on the given side. -/
theorem eventually_side (s : ExtSimplex l) :
    ∀ᶠ v in 𝓝 (0 : ℝ), 0 ≤ sideSign up * (h.point s v (Fin.last k) - z s (Fin.last k)) := by
  have hh := (h.horizontal_iff ((0 : Fin 0 → ℝ), z s, s)).2 rfl
  obtain ⟨δ, ε, g, hg, hev, hpar, -⟩ := exists_chartAt σ hh.1
  set b := g.param (z s, s.1) with hbdef
  have hb : b ∈ g.dom := hg.param_mem
  have hγ := hg.isCurveAt (y := ((0 : Fin 0 → ℝ), z s, s)) hb hg.curve_param.symm
  set f : ℝ → ℝ := fun t => sideSign up * (g.curve (b.1 + t, b.2) (Fin.last k)) with hf
  have hd1 : deriv f 0 = 0 := by
    rw [hf, deriv_const_mul_field, hh.2.deriv_height hγ, mul_zero]
  have hd2 : 0 < deriv (deriv f) 0 := by
    rw [hf, show deriv (fun t => sideSign up * g.curve (b.1 + t, b.2) (Fin.last k)) =
        fun t => sideSign up * deriv (fun t => g.curve (b.1 + t, b.2) (Fin.last k)) t from
      funext fun t => deriv_const_mul_field _, deriv_const_mul_field]
    have := hnd s _ hγ
    rwa [heightDeriv, iteratedDeriv_succ, iteratedDeriv_one] at this
  have hfc : ContinuousAt f 0 :=
    continuousAt_const.mul ((continuous_apply _).continuousAt.comp hγ.contDiffAt.continuousAt)
  have hmin := isLocalMin_of_deriv_deriv_pos hd2 hd1 hfc
  have hm : Continuous fun v => h.memberAt s v :=
    h.continuous_memberAt.comp (continuous_const.prodMk continuous_id)
  have hm0 : h.memberAt s 0 = ⟨_, hh.1⟩ :=
    Subtype.ext (Prod.ext rfl (Prod.ext (h.point_zero s) rfl))
  have ht : Tendsto (fun v => (g.param (h.point s v, s.1)).1 - b.1) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun v => (g.param (h.point s v, s.1)).1 - b.1 :=
      (continuous_fst.comp (g.contDiff_param.continuous.comp ((h.continuous_point.comp
        (continuous_const.prodMk continuous_id)).prodMk continuous_const))).sub continuous_const
    simpa [hbdef, h.point_zero] using hcont.tendsto 0
  filter_upwards [ht.eventually hmin, hm.continuousAt.eventually (hm0 ▸ hev)] with v hv hv'
  simp only [hf, add_zero] at hv
  have e2 : b.2 = s.1 := rfl
  rw [e2, show g.curve (b.1, s.1) = z s from hg.curve_param,
    add_sub_cancel, show g.curve ((g.param (h.point s v, s.1)).1, s.1) = h.point s v from
      hv'.2.symm] at hv
  linarith

/-- The height is on the given side of the extremum. -/
theorem side_level (s : ExtSimplex l) (v : ℝ) :
    0 ≤ sideSign up * level ((σ.I (Fin.last k)).a 0 s) (z s (Fin.last k))
      ((σ.I (Fin.last k)).b (Fin.last _) s) (h.point s v (Fin.last k)) := by
  set L := fun v => sideSign up * level ((σ.I (Fin.last k)).a 0 s) (z s (Fin.last k))
    ((σ.I (Fin.last k)).b (Fin.last _) s) (h.point s v (Fin.last k)) with hL
  obtain ⟨ha, hb⟩ := h.mem_span (Fin.last k) s
  have hcont : Continuous L := continuous_const.mul (continuous_level continuous_const
    continuous_const continuous_const ((continuous_apply _).comp
      (h.continuous_point.comp (continuous_const.prodMk continuous_id))) (fun _ => ha) fun _ => hb)
  have hne : ∀ w, L w = 0 → w = 0 := fun w hw => by
    have e := h.abs_level_point s w
    rw [(mul_eq_zero.1 hw).resolve_left (sideSign_ne_zero up), abs_zero] at e
    have := sq_eq_of_profile_eq (v := w) (w := 0) (by rw [← e]; simp [profile])
    simpa using this
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (h.eventually_side hnd s)
  have hv : v ≠ 0 := by
    rintro rfl
    simp [h.point_zero] at hneg
  obtain ⟨u, hu0, hu1, hu⟩ : ∃ u : ℝ, 0 < u ∧ u < 1 ∧ dist (u * v) 0 < η := by
    refine ⟨min (1 / 2) (η / (2 * |v|)), lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (lt_min (by norm_num) (by positivity))]
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg v)).trans_lt ?_
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (abs_ne_zero.2 hv)]
    linarith
  have hpos : 0 ≤ L (u * v) := by
    have hside := hball hu
    have hmono := (strictMono_level ha hb).monotone
    simp only [hL]
    cases up <;> simp only [sideSign, Bool.false_eq_true, ↓reduceIte] at hside ⊢
    · have := hmono (show h.point s (u * v) (Fin.last k) ≤ z s (Fin.last k) by linarith)
      rw [level_self] at this
      linarith
    · have := hmono (show z s (Fin.last k) ≤ h.point s (u * v) (Fin.last k) by linarith)
      rw [level_self] at this
      linarith
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hu1.le
    ((hcont.comp (continuous_id.mul continuous_const)).continuousOn (s := Icc u 1))
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa [hL] using hneg.le, hpos⟩)
  exact mul_ne_zero (hu0.trans_le hw.1).ne' hv (hne _ hw0)

/-- **The height of a point**: the profile of its parameter towards the edge. -/
theorem point_last (s : ExtSimplex l) (v : ℝ) :
    h.point s v (Fin.last k) = z s (Fin.last k) +
      ((if up then (σ.I (Fin.last k)).b (Fin.last _) s else (σ.I (Fin.last k)).a 0 s) -
        z s (Fin.last k)) * profile v := by
  obtain ⟨ha, hb⟩ := h.mem_span (Fin.last k) s
  have habs := h.abs_level_point s v
  have hside := h.side_level hnd s v
  have hmono := strictMono_level ha hb
  cases up <;> simp only [sideSign, Bool.false_eq_true, ↓reduceIte] at hside ⊢
  · rw [abs_of_nonpos (by linarith)] at habs
    have hle : h.point s v (Fin.last k) ≤ z s (Fin.last k) :=
      hmono.le_iff_le.1 (by rw [level_self]; linarith)
    rw [level_of_ge hle, ← neg_div, div_eq_iff (sub_pos.2 ha).ne'] at habs
    linarith
  · rw [one_mul] at hside
    rw [abs_of_nonneg hside] at habs
    have hle : z s (Fin.last k) ≤ h.point s v (Fin.last k) :=
      hmono.le_iff_le.1 (by rw [level_self]; linarith)
    rw [level_of_le hle, div_eq_iff (sub_pos.2 hb).ne'] at habs
    linarith

/-! ### Smoothness -/

omit hnd in
/-- The points on the vector space of parameters. -/
def pointMap (q : (Fin (l + 1) → ℝ) × ℝ) : Fin (k + 1) → ℝ :=
  h.point (OpenCurve.simplexPoint q.1) q.2

omit hnd in
/-- The points on the vector space are continuous. -/
theorem continuous_pointMap : Continuous h.pointMap :=
  h.continuous_point.comp
    ((OpenCurve.continuous_simplexPoint.comp continuous_fst).prodMk continuous_snd)

omit hnd in
/-- Near a point the points are on a chart, at their times. -/
theorem eventually_chart {w₀ : Fin (l + 1) → ℝ} {v₀ : ℝ} {g : Graph k l}
    (hev : ∀ᶠ y : σ.M in 𝓝 (h.memberAt (OpenCurve.simplexPoint w₀) v₀),
      g.param (y.1.2.1, y.1.2.2.1) ∈ g.dom ∧
        y.1.2.1 = g.curve (g.param (y.1.2.1, y.1.2.2.1))) :
    ∀ᶠ q in 𝓝 (w₀, v₀),
      ((g.param (h.pointMap q, (OpenCurve.simplexPoint q.1).1)).1,
          (OpenCurve.simplexPoint q.1).1) ∈ g.dom ∧
        h.pointMap q = g.curve ((g.param (h.pointMap q, (OpenCurve.simplexPoint q.1).1)).1,
          (OpenCurve.simplexPoint q.1).1) := by
  have hm : Continuous fun q : (Fin (l + 1) → ℝ) × ℝ =>
      h.memberAt (OpenCurve.simplexPoint q.1) q.2 :=
    h.continuous_memberAt.comp
      ((OpenCurve.continuous_simplexPoint.comp continuous_fst).prodMk continuous_snd)
  have hc : Tendsto (fun q : (Fin (l + 1) → ℝ) × ℝ =>
      h.memberAt (OpenCurve.simplexPoint q.1) q.2) (𝓝 (w₀, v₀))
      (𝓝 (h.memberAt (OpenCurve.simplexPoint w₀) v₀)) := hm.tendsto (w₀, v₀)
  refine (hc.eventually hev).mono fun q hq => ?_
  have e : ∀ p w, g.param (p, w) = ((g.param (p, w)).1, w) := fun _ _ => rfl
  simp only [memberAt] at hq
  simp only [pointMap]
  rw [← e]
  exact hq

omit hnd in
/-- The times of the points on a chart are continuous. -/
theorem continuous_time (g : Graph k l) :
    Continuous fun q => (g.param (h.pointMap q, (OpenCurve.simplexPoint q.1).1)).1 :=
  continuous_fst.comp (g.contDiff_param.continuous.comp (h.continuous_pointMap.prodMk
    (OpenCurve.contDiff_simplexPoint_val.continuous.comp continuous_fst)))

/-- **The centres move smoothly**, and their times on a chart at one of them. -/
theorem contDiffAt_centre (w₀ : Fin (l + 1) → ℝ) :
    ContDiffAt ℝ ∞ (fun w => z (OpenCurve.simplexPoint w)) w₀ ∧
      ∀ {δ ε : ℝ} {g : Graph k l}, IsChart σ.M
          ((0 : Fin 0 → ℝ), z (OpenCurve.simplexPoint w₀), OpenCurve.simplexPoint w₀) g δ ε →
        (∀ᶠ y : σ.M in 𝓝 (h.memberAt (OpenCurve.simplexPoint w₀) 0),
          g.param (y.1.2.1, y.1.2.2.1) ∈ g.dom ∧
            y.1.2.1 = g.curve (g.param (y.1.2.1, y.1.2.2.1))) →
        ∃ O, IsOpen O ∧ w₀ ∈ O ∧ ContDiffOn ℝ ∞ (fun w => (g.param (z (OpenCurve.simplexPoint w),
          (OpenCurve.simplexPoint w).1)).1) O := by
  set s₀ := OpenCurve.simplexPoint w₀
  have key : ∀ {δ ε : ℝ} {g : Graph k l}, IsChart σ.M ((0 : Fin 0 → ℝ), z s₀, s₀) g δ ε →
      (∀ᶠ y : σ.M in 𝓝 (h.memberAt s₀ 0), g.param (y.1.2.1, y.1.2.2.1) ∈ g.dom ∧
        y.1.2.1 = g.curve (g.param (y.1.2.1, y.1.2.2.1))) →
      (∃ O, IsOpen O ∧ w₀ ∈ O ∧ ContDiffOn ℝ ∞ (fun w => (g.param (z (OpenCurve.simplexPoint w),
        (OpenCurve.simplexPoint w).1)).1) O) ∧
      ContDiffAt ℝ ∞ (fun w => z (OpenCurve.simplexPoint w)) w₀ := by
    intro δ ε g hg hev
    set π : (Fin (l + 1) → ℝ) → (Fin (l + 1) → ℝ) := fun w => (OpenCurve.simplexPoint w).1
    set T := fun w => (g.param (z (OpenCurve.simplexPoint w), π w)).1
    have hTc : Continuous T :=
      (h.continuous_time g).comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))) |>.congr
        fun w => by simp [T, π, pointMap, h.point_zero]
    have hchart : ∀ᶠ w in 𝓝 w₀, (T w, π w) ∈ g.dom ∧
        z (OpenCurve.simplexPoint w) = g.curve (T w, π w) := by
      have hpm : Continuous fun w : Fin (l + 1) → ℝ => (w, (0 : ℝ)) := by fun_prop
      filter_upwards [hpm.continuousAt.eventually (h.eventually_chart hev)] with w hw
      simpa [pointMap, h.point_zero] using hw
    have hdom : ((T w₀, π w₀) : ℝ × (Fin (l + 1) → ℝ)) ∈ g.dom := hg.param_mem
    let U : Set (ℝ × (Fin (l + 1) → ℝ)) := (fun q => (q.1, π q.2)) ⁻¹' g.dom
    have hpr : ContDiff ℝ ∞ fun q : ℝ × (Fin (l + 1) → ℝ) => (q.1, π q.2) :=
      contDiff_fst.prodMk (OpenCurve.contDiff_simplexPoint_val.comp contDiff_snd)
    let f : ℝ × (Fin (l + 1) → ℝ) → ℝ := fun q => g.velocity (q.1, π q.2) (Fin.last k)
    have hf : ContDiffOn ℝ ∞ f U :=
      ((contDiffOn_pi.1 g.contDiffOn_velocity) (Fin.last k)).comp hpr.contDiffOn fun _ hq => hq
    have hh := (h.horizontal_iff ((0 : Fin 0 → ℝ), z s₀, s₀)).2 rfl
    have hf0 : f (T w₀, w₀) = 0 :=
      hg.velocity_last_eq_zero hg.param_mem hg.curve_param.symm hh.2
    have hfd : fderiv ℝ f (T w₀, w₀) (1, 0) ≠ 0 := by
      have hγ := hg.isCurveAt hg.param_mem hg.curve_param.symm
      have h2 := g.heightDeriv_curve (b := (T w₀, π w₀)) hdom 2
      have hne : (timeDeriv^[2] g.height) (T w₀, π w₀) ≠ 0 := fun e => by
        have := hnd s₀ _ hγ
        rw [show g.param (z s₀, s₀.1) = (T w₀, π w₀) from rfl, h2, e, mul_zero] at this
        exact lt_irrefl _ this
      have hU : U ∈ 𝓝 ((T w₀, w₀) : ℝ × (Fin (l + 1) → ℝ)) :=
        (g.isOpen_dom.preimage hpr.continuous).mem_nhds hdom
      have hd := ((hf.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (T w₀)
        ((hasDerivAt_id (T w₀)).prodMk (hasDerivAt_const (T w₀) w₀))
      rw [← hd.deriv]
      refine fun e => hne (Eq.trans ?_ e)
      rw [Function.iterate_succ_apply', Function.iterate_one]
      have hd' := hasDerivAt_timeDeriv_of_contDiffOn g.isOpen_dom
        (contDiffOn_timeDeriv g.isOpen_dom g.contDiffOn_height) hdom
      rw [← hd'.deriv]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually
        (g.isOpen_dom.mem_nhds (show ((id (T w₀), π w₀) : ℝ × _) ∈ g.dom from hdom))] with a ha
      exact g.timeDeriv_height ha
    obtain ⟨θ, η, φ, hθ, hη, hφ, hφ0, -, hzero⟩ := exists_smoothZeroGraph
      (g.isOpen_dom.preimage hpr.continuous) hf (b := (T w₀, w₀)) hdom hf0 hfd
    have heq : T =ᶠ[𝓝 w₀] φ := by
      filter_upwards [ball_mem_nhds w₀ hη, hTc.continuousAt.eventually (ball_mem_nhds _ hθ),
        hchart] with w hw hTw hzw
      refine ((hzero w hw (T w) hTw).2).1 ?_
      have hh' := (h.horizontal_iff
        ((0 : Fin 0 → ℝ), z (OpenCurve.simplexPoint w), OpenCurve.simplexPoint w)).2 rfl
      exact hg.velocity_last_eq_zero (y := ((0 : Fin 0 → ℝ), _, _)) hzw.1 hzw.2 hh'.2
    have hT : ContDiffAt ℝ ∞ T w₀ := (hφ.contDiffAt (ball_mem_nhds w₀ hη)).congr_of_eventuallyEq heq
    obtain ⟨O, hO, hOo, hw₀O⟩ := _root_.eventually_nhds_iff.1 heq
    refine ⟨⟨ball w₀ η ∩ O, isOpen_ball.inter hOo, ⟨mem_ball_self hη, hw₀O⟩,
      (hφ.mono inter_subset_left).congr fun w hw => hO w hw.2⟩, ?_⟩
    refine ((g.smooth_curve.contDiffAt (g.isOpen_dom.mem_nhds hdom)).comp w₀
      (hT.prodMk OpenCurve.contDiff_simplexPoint_val.contDiffAt)).congr_of_eventuallyEq ?_
    exact hchart.mono fun w hw => hw.2
  obtain ⟨δ, ε, g, hg, hev, -, -⟩ :=
    exists_chartAt σ ((h.horizontal_iff ((0 : Fin 0 → ℝ), z s₀, s₀)).2 rfl).1
  have hm0 : h.memberAt s₀ 0 = ⟨_, ((h.horizontal_iff ((0 : Fin 0 → ℝ), z s₀, s₀)).2 rfl).1⟩ :=
    Subtype.ext (Prod.ext rfl (Prod.ext (h.point_zero s₀) rfl))
  exact ⟨(key hg (hm0 ▸ hev)).2, fun hg hev => (key hg hev).1⟩

omit hnd in
/-- The height of the edge on the vector space of parameters. -/
theorem contDiff_edge : ContDiff ℝ ∞ fun w =>
    if up then (σ.I (Fin.last k)).b (Fin.last _) (OpenCurve.simplexPoint w)
      else (σ.I (Fin.last k)).a 0 (OpenCurve.simplexPoint w) := by
  have key : ∀ {f : ExtSimplex l → ℝ}, ExtSimplex.IsSmooth f →
      ContDiff ℝ ∞ fun w => f (OpenCurve.simplexPoint w) := fun ⟨G, hG, hG'⟩ => by
    simp only [← hG']
    exact hG.comp OpenCurve.contDiff_simplexPoint_val
  cases up
  exacts [key ((σ.I _).smooth_a _), key ((σ.I _).smooth_b _)]

omit hnd in
/-- **Along an interval of times of a chart the parameter is monotone**, increasing where the
velocity points along the tangent vector of the framing. -/
theorem exists_chartParam {x : Total 0 (k + 1) l} {δ ε : ℝ} {g : Graph k l}
    (hg : IsChart σ.M x g δ ε) (s : ExtSimplex l) {J : Set ℝ} (hJ : J.OrdConnected)
    (hJd : ∀ a ∈ J, (a, s.1) ∈ g.dom) :
    ∃ f : ℝ → ℝ, (∀ a ∈ J, ∀ v, h.point s v = g.curve (a, s.1) → f a = v) ∧
      (StrictMonoOn f J ∧ (∀ a ∈ J, ∀ v, h.point s v = g.curve (a, s.1) →
          0 < inner ℝ (tangentAt σ (h.memberAt s v)) (boxVector (g.velocity (a, s.1)))) ∨
        StrictAntiOn f J ∧ ∀ a ∈ J, ∀ v, h.point s v = g.curve (a, s.1) →
          inner ℝ (tangentAt σ (h.memberAt s v)) (boxVector (g.velocity (a, s.1))) < 0) := by
  classical
  let P : ℝ → σ.M := fun a =>
    if ha : (a, s.1) ∈ g.dom then ⟨_, hg.curve_mem ha⟩ else h.memberAt s 0
  have hP : ∀ a ∈ J, (P a).1 = ((0 : Fin 0 → ℝ), g.curve (a, s.1), s) := fun a ha => by
    simp [P, dif_pos (hJd a ha)]
  have hPv : ∀ a ∈ J, ∀ v, h.point s v = g.curve (a, s.1) → P a = h.memberAt s v :=
    fun a ha v e => Subtype.ext ((hP a ha).trans (Prod.ext rfl (Prod.ext e.symm rfl)))
  refine ⟨fun a => arcParam σ z (P a),
    fun a ha v e => by simp only [hPv a ha v e, h.arcParam_memberAt], ?_⟩
  exact (h.exists_strictMonoOn_chart hg hJ hJd P hP).imp
    (fun hm => ⟨hm.1, fun a ha v e => hPv a ha v e ▸ hm.2 a ha⟩)
    fun hm => ⟨hm.1, fun a ha v e => hPv a ha v e ▸ hm.2 a ha⟩

/-- **The root coordinate at a centre**: on a chart there, the parameters of the nearby points
have the squares of a smooth coordinate with the sign of the time from the centre. -/
theorem exists_centreRoot {w₀ : Fin (l + 1) → ℝ} {δ ε : ℝ} {g : Graph k l}
    (hg : IsChart σ.M
      ((0 : Fin 0 → ℝ), z (OpenCurve.simplexPoint w₀), OpenCurve.simplexPoint w₀) g δ ε)
    (hev : ∀ᶠ y : σ.M in 𝓝 (h.memberAt (OpenCurve.simplexPoint w₀) 0),
      g.param (y.1.2.1, y.1.2.2.1) ∈ g.dom ∧ y.1.2.1 = g.curve (g.param (y.1.2.1, y.1.2.2.1)))
    {T : (Fin (l + 1) → ℝ) → ℝ} (hT : T = fun w =>
      (g.param (z (OpenCurve.simplexPoint w), (OpenCurve.simplexPoint w).1)).1) :
    ∃ (ρ : ℝ) (Ψ : ℝ × (Fin (l + 1) → ℝ) → ℝ), 0 < ρ ∧ ContDiffOn ℝ ∞ Ψ (ball (0, w₀) ρ) ∧
      (∃ d : ℝ, 0 < d ∧ HasDerivAt (fun a => Ψ (a, w₀)) d 0) ∧
      ∀ q ∈ ball ((0 : ℝ), w₀) ρ,
        ((T q.2, (OpenCurve.simplexPoint q.2).1) ∈ g.dom ∧
          z (OpenCurve.simplexPoint q.2) = g.curve (T q.2, (OpenCurve.simplexPoint q.2).1)) ∧
        (T q.2 + q.1, (OpenCurve.simplexPoint q.2).1) ∈ g.dom ∧
        ((0 < q.1 → 0 < Ψ q) ∧ (q.1 < 0 → Ψ q < 0) ∧ (q.1 = 0 → Ψ q = 0)) ∧
        ∀ v, h.point (OpenCurve.simplexPoint q.2) v =
          g.curve (T q.2 + q.1, (OpenCurve.simplexPoint q.2).1) → v ^ 2 = Ψ q ^ 2 := by
  subst hT
  set π : (Fin (l + 1) → ℝ) → (Fin (l + 1) → ℝ) := fun w => (OpenCurve.simplexPoint w).1
  set T := fun w => (g.param (z (OpenCurve.simplexPoint w), π w)).1
  have hπ : ContDiff ℝ ∞ π := OpenCurve.contDiff_simplexPoint_val
  have hdom : ((T w₀, π w₀) : ℝ × (Fin (l + 1) → ℝ)) ∈ g.dom := hg.param_mem
  obtain ⟨O₀, hO₀, hw₀O, hTO⟩ := (h.contDiffAt_centre hnd w₀).2 hg hev
  have hzw : ∀ᶠ w in 𝓝 w₀, (T w, π w) ∈ g.dom ∧
      z (OpenCurve.simplexPoint w) = g.curve (T w, π w) := by
    have hpm : Continuous fun w : Fin (l + 1) → ℝ => (w, (0 : ℝ)) := by fun_prop
    filter_upwards [hpm.continuousAt.eventually (h.eventually_chart hev)] with w hw
    simpa [pointMap, h.point_zero, T, π] using hw
  obtain ⟨N, hN, hNo, hw₀N⟩ := _root_.eventually_nhds_iff.1 (hzw.and (hO₀.mem_nhds hw₀O))
  set E := fun w => if up then (σ.I (Fin.last k)).b (Fin.last _) (OpenCurve.simplexPoint w)
    else (σ.I (Fin.last k)).a 0 (OpenCurve.simplexPoint w)
  set D := fun w => sideSign up * (E w - z (OpenCurve.simplexPoint w) (Fin.last k))
  have hDpos : ∀ w, 0 < D w := fun w => by
    obtain ⟨ha, hb⟩ := h.mem_span (Fin.last k) (OpenCurve.simplexPoint w)
    cases up <;> simp only [D, E, sideSign, Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hD : ContDiff ℝ ∞ D := contDiff_const.mul (contDiff_edge.sub
    ((contDiff_apply ℝ ℝ (Fin.last k)).comp
      (contDiff_iff_contDiffAt.2 fun w => (h.contDiffAt_centre hnd w).1)))
  let ι : ℝ × (Fin (l + 1) → ℝ) → ℝ × (Fin (l + 1) → ℝ) := fun q => (T q.2 + q.1, π q.2)
  have hTN : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin (l + 1) → ℝ) => T q.2) (univ ×ˢ N) :=
    hTO.comp contDiff_snd.contDiffOn fun q hq => (hN _ hq.2).2
  have hι : ContDiffOn ℝ ∞ ι (univ ×ˢ N) :=
    (hTN.add contDiff_fst.contDiffOn).prodMk (hπ.comp contDiff_snd).contDiffOn
  let H : ℝ × (Fin (l + 1) → ℝ) → ℝ := fun q =>
    sideSign up * (g.height (ι q) - g.height (T q.2, π q.2))
  let U := (univ ×ˢ N) ∩ ι ⁻¹' g.dom
  have hU : IsOpen U := hι.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hNo) g.isOpen_dom
  have hH : ContDiffOn ℝ ∞ H U := contDiffOn_const.mul ((g.contDiffOn_height.comp
    (hι.mono inter_subset_left) fun q hq => hq.2).sub (g.contDiffOn_height.comp
      ((hTN.prodMk (hπ.comp contDiff_snd).contDiffOn).mono inter_subset_left)
      fun q hq => (hN _ hq.1.2).1.1))
  have hH1 : ∀ w, (0, w) ∈ U → HasDerivAt (fun a => H (a, w)) 0 0 := by
    intro w hw
    obtain ⟨⟨hd, hz⟩, -⟩ := hN w hw.1.2
    have hvel := hg.velocity_last_eq_zero (y := ((0 : Fin 0 → ℝ), _, _)) hd hz
      ((h.horizontal_iff ((0 : Fin 0 → ℝ), _, _)).2 rfl).2
    have hd' : HasDerivAt (fun a => g.curve (T w + a, π w) (Fin.last k))
        (g.velocity (T w, π w) (Fin.last k)) 0 :=
      HasDerivAt.comp_const_add (T w) 0 (by
        simpa using hasDerivAt_pi.1 (g.hasDerivAt_curve hd) (Fin.last k))
    rw [show g.velocity (T w, π w) (Fin.last k) = 0 from hvel] at hd'
    simpa [H, ι, Graph.height] using
      (hd'.sub_const (g.height (T w, π w))).const_mul (sideSign up)
  have hH2 : 0 < deriv (deriv fun a => H (a, w₀)) 0 := by
    have hpos := hnd _ _ (hg.isCurveAt hg.param_mem hg.curve_param.symm)
    rw [heightDeriv, iteratedDeriv_succ, iteratedDeriv_one] at hpos
    simp only [H, ι, Graph.height]
    rw [deriv_deriv_const_mul_sub_const]
    exact hpos
  obtain ⟨ρ, Ψ, hρ, hρU, hΨ, hΨd, hΨq⟩ := exists_rootCoordinate hU hH hNo hD.contDiffOn
    ⟨⟨trivial, hw₀N⟩, by simpa [ι] using hdom⟩ hw₀N (hDpos w₀) (fun w _ => by simp [H, ι]) hH1 hH2
  refine ⟨ρ, Ψ, hρ, hΨ, hΨd, fun q hq => ?_⟩
  obtain ⟨hpos, hneg, hzero, hHD⟩ := hΨq q hq
  have hz := (hN q.2 (hρU hq).1.2).1
  refine ⟨hz, (hρU hq).2, ⟨hpos, hneg, hzero⟩, fun v hv =>
    sq_eq_of_profile_eq (mul_left_cancel₀ (hDpos q.2).ne' ?_)⟩
  rw [← hHD]
  simp only [H, ι, D, Graph.height]
  rw [← hv, ← hz.2, h.point_last hnd]
  ring

/-- **Near the centre of a member the times of the points are smooth**, and do not stand still:
the parameter is the root coordinate of the height, up to a sign. -/
theorem exists_centreCoordinate (w₀ : Fin (l + 1) → ℝ) {δ ε : ℝ} {g : Graph k l}
    (hg : IsChart σ.M
      ((0 : Fin 0 → ℝ), z (OpenCurve.simplexPoint w₀), OpenCurve.simplexPoint w₀) g δ ε)
    (hev : ∀ᶠ y : σ.M in 𝓝 (h.memberAt (OpenCurve.simplexPoint w₀) 0),
      g.param (y.1.2.1, y.1.2.2.1) ∈ g.dom ∧ y.1.2.1 = g.curve (g.param (y.1.2.1, y.1.2.2.1))) :
    ContDiffAt ℝ ∞
        (fun q => (g.param (h.pointMap q, (OpenCurve.simplexPoint q.1).1)).1) (w₀, 0) ∧
      deriv (fun v => (g.param (h.pointMap (w₀, v), (OpenCurve.simplexPoint w₀).1)).1) 0 ≠ 0 := by
  set π : (Fin (l + 1) → ℝ) → (Fin (l + 1) → ℝ) := fun w => (OpenCurve.simplexPoint w).1
  set A := fun q : (Fin (l + 1) → ℝ) × ℝ => (g.param (h.pointMap q, π q.1)).1
  set T := fun w => (g.param (z (OpenCurve.simplexPoint w), π w)).1
  have hA0 : ∀ w, A (w, 0) = T w := fun w => by simp [A, T, pointMap, h.point_zero]
  have hdom : ((T w₀, π w₀) : ℝ × (Fin (l + 1) → ℝ)) ∈ g.dom := hg.param_mem
  obtain ⟨O₀, hO₀, hw₀O, hTO⟩ := (h.contDiffAt_centre hnd w₀).2 hg hev
  have hT : ContDiffAt ℝ ∞ T w₀ := hTO.contDiffAt (hO₀.mem_nhds hw₀O)
  obtain ⟨ρ, Ψ, hρ, hΨ, ⟨d, hd0, hΨd⟩, hq₀⟩ := h.exists_centreRoot hnd hg hev rfl
  let μ := fun w => inner ℝ (tangentAt σ (h.memberAt (OpenCurve.simplexPoint w) 0))
    (boxVector (g.velocity (T w, π w)))
  -- the direction of the parameter along the chart at each centre
  have hdir : ∀ w ∈ ball w₀ ρ, ∃ f : ℝ → ℝ, f (T w) = 0 ∧
      (StrictMonoOn f (ball (T w) ρ) ∧ 0 < μ w ∨ StrictAntiOn f (ball (T w) ρ) ∧ μ w < 0) ∧
      ∀ t ∈ ball (T w) ρ, ∀ v,
        h.point (OpenCurve.simplexPoint w) v = g.curve (t, π w) → f t = v := by
    intro w hw
    have hd : ∀ t ∈ ball (T w) ρ, ((t, π w) : ℝ × _) ∈ g.dom := fun t ht => by
      have := (hq₀ (t - T w, w) (by
        rw [mem_ball, Prod.dist_eq]
        exact max_lt (by simpa [mem_ball, Real.dist_eq] using ht) hw)).2.1
      simpa [T, π] using this
    have hz : h.point (OpenCurve.simplexPoint w) 0 = g.curve (T w, π w) :=
      (h.point_zero _).trans (hq₀ (0, w) (by
        rw [mem_ball, Prod.dist_eq, dist_self]; exact max_lt hρ hw)).1.2
    obtain ⟨f, hfv, hm⟩ := h.exists_chartParam hg (OpenCurve.simplexPoint w)
      (convex_ball (T w) ρ).ordConnected hd
    exact ⟨f, hfv _ (mem_ball_self hρ) 0 hz,
      hm.imp (fun hm => ⟨hm.1, hm.2 _ (mem_ball_self hρ) 0 hz⟩)
        (fun hm => ⟨hm.1, hm.2 _ (mem_ball_self hρ) 0 hz⟩), hfv⟩
  obtain ⟨η, hη, hη₀⟩ : ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ 0 < η * μ w₀ := by
    obtain ⟨-, -, ⟨-, hμ⟩ | ⟨-, hμ⟩, -⟩ := hdir w₀ (mem_ball_self hρ)
    exacts [⟨1, Or.inl rfl, by linarith⟩, ⟨-1, Or.inr rfl, by linarith⟩]
  have hμc : ContinuousAt μ w₀ := by
    have h₁ : Continuous fun w : Fin (l + 1) → ℝ =>
        tangentAt σ (h.memberAt (OpenCurve.simplexPoint w) 0) :=
      (continuous_tangentAt σ).comp (h.continuous_memberAt.comp
        (OpenCurve.continuous_simplexPoint.prodMk continuous_const))
    refine h₁.continuousAt.inner ((boxVectorL k).continuous.continuousAt.comp
      (f := fun w => g.velocity (T w, π w)) ?_)
    exact (g.continuousOn_velocity.continuousAt (g.isOpen_dom.mem_nhds hdom)).comp
      (f := fun w => ((T w, π w) : ℝ × _))
      (hT.continuousAt.prodMk OpenCurve.contDiff_simplexPoint_val.continuous.continuousAt)
  have hτc : ContinuousAt (fun q => A q - T q.1) (w₀, (0 : ℝ)) :=
    (h.continuous_time g).continuousAt.sub
      (hT.continuousAt.comp_of_eq continuous_fst.continuousAt rfl)
  have hmain : ∀ᶠ q in 𝓝 ((w₀, (0 : ℝ)) : (Fin (l + 1) → ℝ) × ℝ),
      η * Ψ (A q - T q.1, q.1) = q.2 := by
    filter_upwards [(hτc.prodMk continuous_fst.continuousAt).preimage_mem_nhds
        (show ball ((0 : ℝ), w₀) ρ ∈ 𝓝 (A (w₀, 0) - T w₀, w₀) by
          rw [hA0, sub_self]; exact ball_mem_nhds _ hρ),
      h.eventually_chart hev, continuous_fst.continuousAt.eventually
        (show ∀ᶠ w in 𝓝 w₀, 0 < η * μ w from
          (continuousAt_const.mul hμc).eventually_const_lt hη₀)] with q hq hchq hμq
    obtain ⟨-, -, hsign, hsq⟩ := hq₀ _ hq
    have hw : A q - T q.1 ∈ ball (0 : ℝ) ρ ∧ q.1 ∈ ball w₀ ρ := by
      have := hq
      rwa [mem_preimage, mem_ball, Prod.dist_eq, max_lt_iff] at this
    obtain ⟨f, hf₀, hf, hfv⟩ := hdir q.1 hw.2
    have hmem : T q.1 + (A q - T q.1) ∈ ball (T q.1) ρ := by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left]
      simpa [mem_ball, Real.dist_eq] using hw.1
    have hpt : h.point (OpenCurve.simplexPoint q.1) q.2 =
        g.curve (T q.1 + (A q - T q.1), π q.1) := by
      rw [add_sub_cancel]
      exact hchq.2
    have hfq := hfv _ hmem _ hpt
    have hsq' : f (T q.1 + (A q - T q.1)) ^ 2 = Ψ (A q - T q.1, q.1) ^ 2 := by
      rw [hfq]; exact hsq _ hpt
    rw [← hfq]
    rcases hη with rfl | rfl <;> rcases hf with ⟨hf, hμ⟩ | ⟨hf, hμ⟩ <;> try linarith
    · rw [one_mul, eq_of_sq_eq_of_strictMonoOn (mem_ball_self hρ) hmem hf₀ hsq' hsign hf]
    · rw [neg_one_mul, eq_neg_of_sq_eq_of_strictAntiOn (mem_ball_self hρ) hmem hf₀ hsq' hsign hf]
  obtain ⟨hτ, hτd⟩ := contDiffAt_of_coordinate (Φ := fun p => η * Ψ p) isOpen_ball
    (contDiffOn_const.mul hΨ) (mem_ball_self hρ) (hΨd.const_mul η)
    (mul_ne_zero (left_ne_zero_of_mul hη₀.ne') hd0.ne') (by simp [hA0]) hτc hmain
  have hTfst : ContDiffAt ℝ ∞ (fun q : (Fin (l + 1) → ℝ) × ℝ => T q.1) (w₀, (0 : ℝ)) :=
    ContDiffAt.comp (f := Prod.fst) (w₀, (0 : ℝ)) hT contDiffAt_fst
  refine ⟨(hτ.add hTfst).congr_of_eventuallyEq (Eventually.of_forall fun q => by simp), ?_⟩
  simpa [deriv_sub_const_fun] using hτd

/-- **The points depend smoothly on the parameter and the member.** -/
theorem contDiff_pointMap : ContDiff ℝ ∞ h.pointMap := by
  refine contDiff_iff_contDiffAt.2 fun ⟨w₀, v₀⟩ => ?_
  set π : (Fin (l + 1) → ℝ) → (Fin (l + 1) → ℝ) := fun w => (OpenCurve.simplexPoint w).1
  set s₀ := OpenCurve.simplexPoint w₀
  obtain ⟨δ, ε, g, hg, hev, -, -⟩ := exists_chartAt σ (h.point_mem s₀ v₀)
  set A := fun q : (Fin (l + 1) → ℝ) × ℝ => (g.param (h.pointMap q, π q.1)).1
  have hch := h.eventually_chart (v₀ := v₀) hev
  suffices hA : ContDiffAt ℝ ∞ A (w₀, v₀) by
    refine ((g.smooth_curve.contDiffAt (g.isOpen_dom.mem_nhds hch.self_of_nhds.1)).comp
      (f := fun q => (A q, π q.1)) (w₀, v₀)
        (hA.prodMk (ContDiffAt.comp (f := Prod.fst) (w₀, v₀)
          OpenCurve.contDiff_simplexPoint_val.contDiffAt
          contDiffAt_fst))
      ).congr_of_eventuallyEq ?_
    exact hch.mono fun q hq => hq.2
  by_cases hv : v₀ = 0
  · subst hv
    simp only [h.point_zero] at hg
    exact (h.exists_centreCoordinate hnd w₀ hg hev).1
  set E := fun w => if up then (σ.I (Fin.last k)).b (Fin.last _) (OpenCurve.simplexPoint w)
    else (σ.I (Fin.last k)).a 0 (OpenCurve.simplexPoint w)
  let f : ℝ × ((Fin (l + 1) → ℝ) × ℝ) → ℝ := fun p => g.height (p.1, π p.2.1) -
    (z (OpenCurve.simplexPoint p.2.1) (Fin.last k) +
      (E p.2.1 - z (OpenCurve.simplexPoint p.2.1) (Fin.last k)) * profile p.2.2)
  have hpr : ContDiff ℝ ∞ fun p : ℝ × ((Fin (l + 1) → ℝ) × ℝ) => (p.1, π p.2.1) :=
    contDiff_fst.prodMk (OpenCurve.contDiff_simplexPoint_val.comp contDiff_snd.fst)
  have hz : ContDiff ℝ ∞ fun w => z (OpenCurve.simplexPoint w) (Fin.last k) :=
    (contDiff_apply ℝ ℝ (Fin.last k)).comp
      (contDiff_iff_contDiffAt.2 fun w => (h.contDiffAt_centre hnd w).1)
  have hf : ContDiffOn ℝ ∞ f ((fun p => (p.1, π p.2.1)) ⁻¹' g.dom) := by
    refine (g.contDiffOn_height.comp hpr.contDiffOn fun _ hp => hp).sub (ContDiff.contDiffOn ?_)
    exact (hz.comp contDiff_snd.fst).add (((contDiff_edge.comp contDiff_snd.fst).sub
      (hz.comp contDiff_snd.fst)).mul (contDiff_profile.comp contDiff_snd.snd))
  have hf0 : ∀ q, h.pointMap q = g.curve (A q, π q.1) → f (A q, q) = 0 := fun q hq => by
    simp only [f, Graph.height]
    rw [← hq]
    simp [pointMap, h.point_last hnd, E]
  have hdom : ((A (w₀, v₀), π w₀) : ℝ × _) ∈ g.dom := hch.self_of_nhds.1
  have hfd : fderiv ℝ f (A (w₀, v₀), w₀, v₀) (1, 0) ≠ 0 := by
    have hopen := g.isOpen_dom.preimage hpr.continuous
    have hd : HasDerivAt (fun t => f (t, w₀, v₀)) (g.velocity (A (w₀, v₀), π w₀) (Fin.last k))
        (A (w₀, v₀)) := by
      simp only [f, Graph.height]
      exact ((hasDerivAt_pi.1 (g.hasDerivAt_curve hdom)) (Fin.last k)).sub_const _
    rw [(hasDerivAt_prodMk_const (hf.contDiffAt
      (hopen.mem_nhds (x := (A (w₀, v₀), w₀, v₀)) hdom))).unique hd]
    intro e
    have hh : IsHorizontal σ.M ((0 : Fin 0 → ℝ), g.curve (A (w₀, v₀), π w₀), s₀) :=
      (hg.horizontal_iff (s := s₀) hdom).2 e
    rw [← show h.pointMap (w₀, v₀) = g.curve (A (w₀, v₀), π w₀) from hch.self_of_nhds.2] at hh
    have h0 := h.arcParam_memberAt s₀ v₀
    rw [arcParam, signedLevel, (tangentRise_eq_zero_iff σ (h.memberAt s₀ v₀)).2 hh,
      Real.sign_zero, zero_mul, signedRoot_zero] at h0
    exact hv h0.symm
  obtain ⟨θ, ζ, t, hθ, hζ, ht, -, -, hzero⟩ := exists_smoothZeroGraph
    (g.isOpen_dom.preimage hpr.continuous) hf (b := (A (w₀, v₀), w₀, v₀)) hdom
      (hf0 _ hch.self_of_nhds.2) hfd
  refine (ht.contDiffAt (ball_mem_nhds _ hζ)).congr_of_eventuallyEq ?_
  filter_upwards [hch, ball_mem_nhds _ hζ,
    (h.continuous_time g).continuousAt.eventually (ball_mem_nhds _ hθ)] with q hq hqζ hqθ
  exact ((hzero q hqζ _ hqθ).2).1 (hf0 q hq.2)

/-- The points of a member move smoothly. -/
theorem contDiff_point (s : ExtSimplex l) : ContDiff ℝ ∞ (h.point s) := by
  have e : h.point s = fun v => h.pointMap (s.1, v) := funext fun v => by
    rw [pointMap, OpenCurve.simplexPoint_val]
  rw [e]
  exact (h.contDiff_pointMap hnd).comp (contDiff_const.prodMk contDiff_id)

/-- Away from the centre the height of the points moves. -/
theorem deriv_point_last_ne_zero (s : ExtSimplex l) {v : ℝ} (hv : v ≠ 0) :
    deriv (fun t => h.point s t (Fin.last k)) v ≠ 0 := by
  have hd : HasDerivAt (fun t => h.point s t (Fin.last k))
      (((if up then (σ.I (Fin.last k)).b (Fin.last _) s else (σ.I (Fin.last k)).a 0 s) -
        z s (Fin.last k)) * (2 * v / (1 + v ^ 2) ^ 2)) v := by
    simp only [h.point_last hnd]
    exact ((hasDerivAt_profile v).const_mul _).const_add _
  obtain ⟨ha, hb⟩ := h.mem_span (Fin.last k) s
  rw [hd.deriv]
  refine mul_ne_zero (sub_ne_zero.2 ?_) (div_ne_zero (mul_ne_zero two_ne_zero hv) (by positivity))
  split
  exacts [hb.ne', ha.ne]

/-- **The velocity of the points**: it is not zero and is a positive multiple of the unit tangent
vector of the framing. -/
theorem velocity_point (s : ExtSimplex l) (v : ℝ) :
    deriv (h.point s) v ≠ 0 ∧ boxVector (deriv (h.point s) v) =
      ‖boxVector (deriv (h.point s) v)‖ • tangentAt σ (h.memberAt s v) := by
  obtain ⟨δ, ε, g, hg, hev, -, -⟩ := exists_chartAt σ (h.point_mem s v)
  set A := fun t => (g.param (h.point s t, s.1)).1 with hA
  have hAd : HasDerivAt A (deriv A v) v :=
    (((contDiff_fst.comp (g.contDiff_param.comp
      ((h.contDiff_point hnd s).prodMk contDiff_const))).differentiable (by simp)) v).hasDerivAt
  have hnear : ∀ᶠ t in 𝓝 v, (A t, s.1) ∈ g.dom ∧ h.point s t = g.curve (A t, s.1) := by
    have hm : Continuous fun t => h.memberAt s t :=
      h.continuous_memberAt.comp (continuous_const.prodMk continuous_id)
    exact (hm.continuousAt.eventually hev).mono fun t ht => ht
  have hdom : (A v, s.1) ∈ g.dom := hnear.self_of_nhds.1
  have hvel : deriv (h.point s) v = deriv A v • g.velocity (A v, s.1) := by
    have := ((g.hasDerivAt_curve (q := (A v, s.1)) hdom).scomp v hAd).congr_of_eventuallyEq
      (hnear.mono fun t ht => ht.2)
    exact this.deriv
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (g.isOpen_dom.preimage
      (continuous_id.prodMk continuous_const : Continuous fun a : ℝ => (a, s.1)))
    (A v) hdom
  obtain ⟨f, hfv, hf⟩ := h.exists_chartParam hg s (convex_ball (A v) r).ordConnected
    fun a ha => hball ha
  have hfA : ∀ᶠ t in 𝓝 v, A t ∈ ball (A v) r ∧ f (A t) = t :=
    ((hAd.continuousAt.eventually (ball_mem_nhds _ hr)).and hnear).mono fun t ht =>
      ⟨ht.1, hfv _ ht.1 t ht.2.2⟩
  set μ := inner ℝ (tangentAt σ (h.memberAt s v)) (boxVector (g.velocity (A v, s.1))) with hμdef
  have hpt := hnear.self_of_nhds.2
  have hprod : 0 ≤ deriv A v * μ ∧ μ ≠ 0 := by
    rcases hf with ⟨hm, hμ⟩ | ⟨hm, hμ⟩ <;> have hμv := hμ _ (mem_ball_self hr) v hpt
    · exact ⟨mul_nonneg (nonneg_of_hasDerivAt_of_rightInverse hm hAd hfA) hμv.le, hμv.ne'⟩
    · exact ⟨mul_nonneg_of_nonpos_of_nonpos (nonpos_of_hasDerivAt_of_rightInverse hm hAd hfA)
        hμv.le, hμv.ne⟩
  have hA0 : deriv A v ≠ 0 := by
    by_cases hv : v = 0
    · subst hv
      intro e
      simp only [h.point_zero] at hg
      have hg' := hg
      rw [← OpenCurve.simplexPoint_val s] at hg'
      have := (h.exists_centreCoordinate hnd s.1 hg' (by rwa [OpenCurve.simplexPoint_val])).2
      rw [OpenCurve.simplexPoint_val] at this
      simp only [pointMap, OpenCurve.simplexPoint_val] at this
      exact this e
    · intro e
      refine h.deriv_point_last_ne_zero hnd s hv ?_
      have hd := hasDerivAt_pi.1
        (((h.contDiff_point hnd s).differentiable (by simp)) v).hasDerivAt (Fin.last k)
      rw [hvel, e, zero_smul, Pi.zero_apply] at hd
      exact hd.deriv
  obtain ⟨m, hm⟩ := exists_smul_tangentAt σ (h.memberAt s v) (y := g.velocity (A v, s.1)) (by
    rw [show (h.memberAt s v).1 = ((0 : Fin 0 → ℝ), g.curve (A v, s.1), s) from
      Prod.ext rfl (Prod.ext hpt rfl)]
    exact hg.velocity_mem hdom)
  have hn : ‖tangentAt σ (h.memberAt s v)‖ = 1 := by simp [tangentAt]
  have hmμ : μ = m := by simp [hμdef, hm, real_inner_smul_right, hn]
  have hbox : boxVector (deriv (h.point s) v) =
      (deriv A v * μ) • tangentAt σ (h.memberAt s v) := by
    rw [hvel, ← boxVectorL_apply, map_smul, boxVectorL_apply, hm, smul_smul, hmμ]
  refine ⟨fun e => ?_, ?_⟩
  · rw [e, show boxVector (0 : Fin (k + 1) → ℝ) = 0 from map_zero (boxVectorL k), eq_comm,
      smul_eq_zero] at hbox
    exact hbox.elim (mul_ne_zero hA0 hprod.2) fun e' => by simp [e'] at hn
  · rw [hbox, norm_smul, hn, mul_one, Real.norm_of_nonneg hprod.1]

end IsCentredArc

end TangleGeneral.Generation
