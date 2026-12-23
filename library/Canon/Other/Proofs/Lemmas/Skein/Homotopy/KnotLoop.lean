import Canon.Other.Proofs.Lemmas.Skein.Homotopy.EmbeddedFamily
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.NullSets
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PushWindow
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop

/-!
# Knots in every free homotopy class of a three-manifold

A smooth closed curve in a three-manifold, possibly with boundary, is made an embedded framed
circle by finitely many pushes in chart windows. On the core of each window the push adds a
constant, a multiple of a periodic function with non-zero derivative and, to the framing, a
constant; for almost all amounts the core becomes immersed, framed and disjoint from the rest of
the curve.
-/

noncomputable section

open Set Filter Bundle Function MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A function of period one with non-zero derivative near `a`. -/
def phaseSin (a t : ℝ) : ℝ := Real.sin (2 * Real.pi * (t - a))

/-- The pushes by which a curve of framed points may be moved in a window. -/
def bandParams (W : PushWindow I M) : Set (ℝ × E × E × E) :=
  {θ | θ.1 ∈ Ioo (-1 : ℝ) 1 ∧ ‖θ.2.1‖ + ‖θ.2.2.1‖ < W.radius}

variable (I) in
/-- The curve `b` pushed in the window `W` around the parameter `a` by `θ = (c, u, v, e)`, cut off
by `β`: points move by `c ^ 2` times the direction plus `v + phaseSin a · u`, framings by `e`. -/
def bandPush (W : PushWindow I M) (β : ℝ → ℝ) (a : ℝ) (b : ℝ → TangentBundle I M)
    (r : (ℝ × E × E × E) × ℝ) : TangentBundle I M :=
  if β r.2 = 0 then b r.2
  else tangentPoint I W.centre (tangentCoord I W.centre (b r.2) +
    (β r.2 • W.shift (r.1.1, r.1.2.2.1 + phaseSin a r.2 • r.1.2.1), β r.2 • r.1.2.2.2))

variable {W : PushWindow I M} {β : ℝ → ℝ} {a : ℝ} {b : ℝ → TangentBundle I M}

omit [IsManifold I ∞ M] in
lemma isOpen_bandParams (W : PushWindow I M) : IsOpen (bandParams W) :=
  (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt (f := fun θ : ℝ × E × E × E => ‖θ.2.1‖ + ‖θ.2.2.1‖) (by fun_prop) continuous_const)

omit [IsManifold I ∞ M] in
lemma zero_mem_bandParams (W : PushWindow I M) : (0 : ℝ × E × E × E) ∈ bandParams W :=
  ⟨by simp, by simpa using W.radius_pos⟩

omit [IsManifold I ∞ M] in
lemma smul_mem_bandParams {θ : ℝ × E × E × E} (hθ : θ ∈ bandParams W) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : s • θ ∈ bandParams W := by
  obtain ⟨⟨h2, h3⟩, h4⟩ := hθ
  refine ⟨?_, ?_⟩
  · show s * θ.1 ∈ Ioo (-1 : ℝ) 1
    constructor <;> rcases le_total 0 θ.1 with h | h <;> nlinarith
  · show ‖s • θ.2.1‖ + ‖s • θ.2.2.1‖ < W.radius
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h0]
    nlinarith [norm_nonneg θ.2.1, norm_nonneg θ.2.2.1]

omit [IsManifold I ∞ M] in
lemma shift_params {θ : ℝ × E × E × E} (hθ : θ ∈ bandParams W) (t : ℝ) :
    (θ.1, θ.2.2.1 + phaseSin a t • θ.2.1) ∈ W.params := by
  refine ⟨hθ.1, ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, Real.norm_eq_abs]
  nlinarith [hθ.2, Real.abs_sin_le_one (2 * Real.pi * (t - a)), norm_nonneg θ.2.1,
    show |phaseSin a t| = |Real.sin (2 * Real.pi * (t - a))| from rfl]

lemma bandPush_zero (hdom : ∀ t ∈ tsupport β, (b t).proj ∈ W.dom) (t : ℝ) :
    bandPush I W β a b (0, t) = b t := by
  unfold bandPush
  split_ifs with h
  · rfl
  · simp only at h
    simp [PushWindow.shift, Prod.mk_zero_zero,
      tangentPoint_tangentCoord (hdom t (subset_closure h)).1]

omit [IsManifold I ∞ M] in
lemma bandPush_periodic (hb : Periodic b 1) (hβ : Periodic β 1) (θ : ℝ × E × E × E) :
    Periodic (fun t => bandPush I W β a b (θ, t)) 1 := fun t => by
  have : phaseSin a (t + 1) = phaseSin a t := by
    simp [phaseSin, show 2 * Real.pi * (t + 1 - a) = 2 * Real.pi * (t - a) + 2 * Real.pi by ring]
  simp only [bandPush, hb t, hβ t, this]

section Coord

variable (hβ01 : ∀ t, β t ∈ Icc (0 : ℝ) 1) (hdom : ∀ t ∈ tsupport β, (b t).proj ∈ W.dom)

omit [IsManifold I ∞ M] in
include hdom in
lemma proj_mem_source_of_bandPush {θ : ℝ × E × E × E} {t : ℝ}
    (h : (bandPush I W β a b (θ, t)).proj ∈ (extChartAt I W.centre).source) :
    (b t).proj ∈ (extChartAt I W.centre).source := by
  unfold bandPush at h
  split_ifs at h with h'
  · exact h
  · exact (hdom t (subset_closure h')).1

include hβ01 hdom in
lemma tangentCoord_bandPush {θ : ℝ × E × E × E} (hθ : θ ∈ bandParams W) {t : ℝ}
    (ht : (b t).proj ∈ (extChartAt I W.centre).source) :
    (bandPush I W β a b (θ, t)).proj ∈ (extChartAt I W.centre).source ∧
    tangentCoord I W.centre (bandPush I W β a b (θ, t)) = tangentCoord I W.centre (b t) +
      (β t • W.shift (θ.1, θ.2.2.1 + phaseSin a t • θ.2.1), β t • θ.2.2.2) := by
  unfold bandPush
  split_ifs with h
  · simp only at h
    exact ⟨ht, by simp [h, Prod.mk_zero_zero]⟩
  · simp only at h
    have hm := (W.push_mem (hdom t (subset_closure h)) (shift_params (a := a) hθ t) (hβ01 t).1
      (hβ01 t).2).1
    exact ⟨(extChartAt I W.centre).map_target hm, tangentCoord_tangentPoint hm⟩

include hβ01 hdom in
/-- A pushed curve depends smoothly on the push and the parameter. -/
lemma contMDiffOn_bandPush (hb : ContMDiff 𝓘(ℝ) I.tangent ∞ b) (hβ : ContDiff ℝ ∞ β) :
    ContMDiffOn 𝓘(ℝ, (ℝ × E × E × E) × ℝ) I.tangent ∞ (bandPush I W β a b)
      (bandParams W ×ˢ univ) := by
  rintro ⟨θ, t⟩ ⟨hθ, -⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases ht : t ∈ tsupport β
  · set S : Set ((ℝ × E × E × E) × ℝ) := bandParams W ×ˢ ((fun t => (b t).proj) ⁻¹' W.dom)
    have hproj : Continuous fun t => (b t).proj :=
      (FiberBundle.continuous_proj E _).comp hb.continuous
    have hS : S ∈ 𝓝 (θ, t) :=
      (((isOpen_bandParams W).prod (W.isOpen_dom.preimage hproj)).mem_nhds ⟨hθ, hdom t ht⟩)
    have hsm : ContMDiffAt 𝓘(ℝ, (ℝ × E × E × E) × ℝ) 𝓘(ℝ, E × E) ∞
        (fun r => tangentCoord I W.centre (b r.2) +
          (β r.2 • W.shift (r.1.1, r.1.2.2.1 + phaseSin a r.2 • r.1.2.1),
            β r.2 • r.1.2.2.2)) (θ, t) := by
      refine contMDiffAt_iff_contDiffAt.2 (ContDiffAt.add ?_ (ContDiff.contDiffAt ?_))
      · exact (contDiffAt_tangentCoord (hb t) (hdom t ht).1).comp (θ, t) contDiffAt_snd
      · have hβ' : ContDiff ℝ ∞ fun r : (ℝ × E × E × E) × ℝ => β r.2 := hβ.comp contDiff_snd
        unfold PushWindow.shift phaseSin
        fun_prop
    have hmaps : MapsTo (fun r : (ℝ × E × E × E) × ℝ => tangentCoord I W.centre (b r.2) +
        (β r.2 • W.shift (r.1.1, r.1.2.2.1 + phaseSin a r.2 • r.1.2.1), β r.2 • r.1.2.2.2)) S
        ((extChartAt I W.centre).target ×ˢ univ) := fun r hr =>
      ⟨(W.push_mem hr.2 (shift_params (a := a) hr.1 r.2) (hβ01 r.2).1 (hβ01 r.2).2).1, trivial⟩
    refine (((contMDiffOn_tangentPoint (I := I) W.centre _ (hmaps (mem_of_mem_nhds hS))).comp
      (θ, t) hsm.contMDiffWithinAt hmaps).contMDiffAt hS).congr_of_eventuallyEq ?_
    filter_upwards [hS] with r hr
    unfold bandPush
    split_ifs with h
    · simp [h, Prod.mk_zero_zero, tangentPoint_tangentCoord hr.2.1]
    · rfl
  · refine ((hb t).comp (θ, t) contDiff_snd.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport β).isOpen_compl.mem_nhds ht)] with r hr
    have h : β r.2 = 0 := notMem_support.1 fun h => hr (subset_closure h)
    simp [bandPush, h]

end Coord

/-- The parameters within `r` of `a` and their translates, measured by the sine. -/
def periodicInterval (a r : ℝ) : Set ℝ := {t | |Real.sin (Real.pi * (t - a))| ≤ r}

lemma add_intCast_mem_periodicInterval {a r t : ℝ} (k : ℤ) :
    t + k ∈ periodicInterval a r ↔ t ∈ periodicInterval a r := by
  simp only [periodicInterval, mem_ofPred_eq]
  rw [show Real.pi * (t + k - a) = Real.pi * (t - a) + k * Real.pi by ring,
    Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]

lemma exists_int_abs_sub_le {a r t : ℝ} (h : t ∈ periodicInterval a r) :
    ∃ k : ℤ, |t - k - a| ≤ r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans h
  obtain ⟨k, hk⟩ := exists_int_dist_le (a := 0) (b := a) (r := r) (p := (0, t))
    ⟨by simpa using hr, h⟩
  exact ⟨k, by simpa [Prod.dist_eq, Real.dist_eq, hr, sub_sub, add_comm] using hk⟩

/-- On a short periodic interval the phase determines the parameter up to the period. -/
lemma exists_int_of_phaseSin_eq {a r s t : ℝ} (hr : r ≤ 1 / 4) (hs : s ∈ periodicInterval a r)
    (ht : t ∈ periodicInterval a r) (h : phaseSin a s = phaseSin a t) : ∃ k : ℤ, t = s + k := by
  obtain ⟨k, hk⟩ := exists_int_abs_sub_le hs
  obtain ⟨l, hl⟩ := exists_int_abs_sub_le ht
  have hmem : ∀ x : ℝ, |x| ≤ r → 2 * Real.pi * x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro x hx
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    constructor <;> nlinarith [Real.pi_pos]
  have hsin : ∀ (x : ℝ) (m : ℤ), phaseSin a x =
      Real.sin (2 * Real.pi * (x - m - a)) := fun x m => by
    rw [phaseSin,
      show 2 * Real.pi * (x - m - a) = 2 * Real.pi * (x - a) - m * (2 * Real.pi) by ring,
      Real.sin_sub_int_mul_two_pi]
  rw [hsin s k, hsin t l] at h
  have := mul_left_cancel₀ (by positivity) (Real.injOn_sin (hmem _ hk) (hmem _ hl) h)
  exact ⟨l - k, by push_cast; linarith⟩

lemma cos_phase_ne_zero {a r t : ℝ} (hr : r ≤ 1 / 4) (h : t ∈ periodicInterval a r) :
    Real.cos (2 * Real.pi * (t - a)) ≠ 0 := by
  have h' : Real.sin (Real.pi * (t - a)) ^ 2 ≤ (1 / 4) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.trans hr) 2
  rw [show 2 * Real.pi * (t - a) = 2 * (Real.pi * (t - a)) by ring, Real.cos_two_mul,
    Real.cos_sq']
  nlinarith

variable [FiniteDimensional ℝ E]

/-- Arbitrarily small pushes make the core of a window immersed, framed and disjoint from all other
parameters. -/
lemma exists_bandPush_core (hE : Module.finrank ℝ E = 3) (hb : ContMDiff 𝓘(ℝ) I.tangent ∞ b)
    (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ t, β t ∈ Icc (0 : ℝ) 1)
    (hdom : ∀ t ∈ tsupport β, (b t).proj ∈ W.dom) {r : ℝ} (hr : r ≤ 1 / 4)
    (hsupp : ∀ t, β t ≠ 0 → t ∈ periodicInterval a r) {C : Set ℝ} (hC : IsOpen C)
    (hone : ∀ t ∈ C, β t = 1) {P : Set (ℝ × E × E × E)} (hP : P ∈ 𝓝 0) :
    ∃ θ ∈ P, θ ∈ bandParams W ∧ ∀ s ∈ C,
      LinearIndependent ℝ ![curveVelocity I (fun t => (bandPush I W β a b (θ, t)).proj) s,
        (bandPush I W β a b (θ, s)).2] ∧
      ∀ t, (bandPush I W β a b (θ, s)).proj = (bandPush I W β a b (θ, t)).proj →
        ∃ k : ℤ, t = s + k := by
  borelize E
  let μ : Measure E := Measure.addHaarMeasure (Module.finBasis ℝ E).parallelepiped
  set c := W.centre
  set p : ℝ → E := fun t => (tangentCoord I c (b t)).1
  set V : ℝ → E := fun t => (tangentCoord I c (b t)).2
  set D : Set ℝ := {t | (b t).proj ∈ (extChartAt I c).source}
  have hp : ∀ t ∈ D, ContDiffAt ℝ ∞ p t := fun t ht => (contDiffAt_tangentCoord (hb t) ht).fst
  have hdp : ∀ t ∈ D, DifferentiableAt ℝ (deriv p) t := fun t ht => by
    rw [show deriv p = fun u => fderiv ℝ p u 1 from funext fun u => fderiv_apply_one_eq_deriv.symm]
    exact (((hp t ht).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have hCsupp : ∀ t ∈ C, t ∈ tsupport β := fun t ht => subset_closure (by simp [hone t ht])
  have hCD : ∀ t ∈ C, t ∈ D := fun t ht => (hdom t (hCsupp t ht)).1
  set ρ' : ℝ → ℝ := fun t => Real.cos (2 * Real.pi * (t - a)) * (2 * Real.pi)
  have hρ' : ∀ t, HasDerivAt (phaseSin a) (ρ' t) t := fun t => by
    have := (((hasDerivAt_id t).sub_const a).const_mul (2 * Real.pi)).sin
    simp only [id, mul_one] at this
    exact this
  have hρdiff : Differentiable ℝ (phaseSin a) := fun t => (hρ' t).differentiableAt
  have hρ0 : ∀ t ∈ C, ρ' t ≠ 0 := fun t ht =>
    mul_ne_zero (cos_phase_ne_zero hr (hsupp t (by simp [hone t ht]))) (by positivity)
  have hdim2 : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ E := by simp [hE]
  have hdim1 : Module.finrank ℝ ℝ < Module.finrank ℝ E := by simp [hE]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem hP ((isOpen_bandParams W).mem_nhds (zero_mem_bandParams W)))
  set l : ℝ := ε / 2
  have hl : 0 < l := by positivity
  have hl2 : l ^ 2 ≠ 0 := by positivity
  -- immersion and injectivity on the plateau
  let f₁ : ℝ → E := fun t => -((l ^ 2 * ρ' t)⁻¹ • deriv p t)
  let f₂ : ℝ × ℝ → E := fun x =>
    -((l ^ 2 * (phaseSin a x.1 - phaseSin a x.2))⁻¹ • (p x.1 - p x.2))
  let S₂ : Set (ℝ × ℝ) := {x | x.1 ∈ C ∧ x.2 ∈ D ∧ phaseSin a x.1 ≠ phaseSin a x.2}
  obtain ⟨u, hu, hu'⟩ := exists_mem_notMem_of_null μ (U := Metric.ball (0 : E) l)
    Metric.isOpen_ball (Metric.nonempty_ball.2 hl) (B := f₁ '' C ∪ f₂ '' S₂)
    (measure_union_null
      (null_image_of_finrank_lt μ hdim1 f₁ fun t ht => (DifferentiableAt.smul
        ((show DifferentiableAt ℝ (fun t => l ^ 2 * ρ' t) t by
          simp only [ρ']; fun_prop).inv (mul_ne_zero hl2 (hρ0 t ht))) (hdp t (hCD t ht))).neg)
      (null_image_of_finrank_lt μ hdim2 f₂ fun x hx => (DifferentiableAt.smul
        ((((hρdiff _).comp x differentiableAt_fst).sub
          ((hρdiff _).comp x differentiableAt_snd)).const_mul _ |>.inv
            (mul_ne_zero hl2 (sub_ne_zero.2 hx.2.2)))
        ((((hp _ (hCD _ hx.1)).differentiableAt (by simp)).comp x differentiableAt_fst).sub
          (((hp _ hx.2.1).differentiableAt (by simp)).comp x differentiableAt_snd))).neg))
  -- disjointness from the rest
  let f₃ : ℝ × ℝ → E := fun x => ((1 - β x.2) * l ^ 2)⁻¹ •
    (p x.2 - p x.1 + (β x.2 * l ^ 2 * phaseSin a x.2) • u - (l ^ 2 * phaseSin a x.1) • u) -
      W.direction
  let S₃ : Set (ℝ × ℝ) := {x | x.1 ∈ C ∧ x.2 ∈ D ∧ β x.2 ≠ 1}
  have hβd : Differentiable ℝ β := hβ.differentiable (by simp)
  obtain ⟨v, hv, hv'⟩ := exists_mem_notMem_of_null μ (U := Metric.ball (0 : E) l)
    Metric.isOpen_ball (Metric.nonempty_ball.2 hl) (B := f₃ '' S₃)
    (null_image_of_finrank_lt μ hdim2 f₃ fun x hx => by
      have h1 : DifferentiableAt ℝ (fun x : ℝ × ℝ => ((1 - β x.2) * l ^ 2)⁻¹) x :=
        DifferentiableAt.inv (by fun_prop)
          (mul_ne_zero (sub_ne_zero.2 (Ne.symm hx.2.2)) hl2)
      have h2 : DifferentiableAt ℝ (fun x : ℝ × ℝ => p x.1) x :=
        ((hp _ (hCD _ hx.1)).differentiableAt (by simp)).comp x differentiableAt_fst
      have h3 : DifferentiableAt ℝ (fun x : ℝ × ℝ => p x.2) x :=
        ((hp _ hx.2.1).differentiableAt (by simp)).comp x differentiableAt_snd
      exact (h1.smul (((h3.sub h2).add ((show DifferentiableAt ℝ
        (fun x : ℝ × ℝ => β x.2 * l ^ 2 * phaseSin a x.2) x by fun_prop).smul_const u)).sub
          ((show DifferentiableAt ℝ (fun x : ℝ × ℝ => l ^ 2 * phaseSin a x.1) x by
            fun_prop).smul_const u))).sub_const _)
  -- framing
  let f₄ : ℝ × ℝ → E := fun x => x.2 • (deriv p x.1 + (l ^ 2 * ρ' x.1) • u) - V x.1
  obtain ⟨e, he, he'⟩ := exists_mem_notMem_of_null μ (U := Metric.ball (0 : E) l)
    Metric.isOpen_ball (Metric.nonempty_ball.2 hl) (B := f₄ '' (C ×ˢ univ))
    (null_image_of_finrank_lt μ hdim2 f₄ fun x hx => by
      have h1 : DifferentiableAt ℝ (fun x : ℝ × ℝ => deriv p x.1) x :=
        (hdp _ (hCD _ hx.1)).comp x differentiableAt_fst
      have h2 : DifferentiableAt ℝ (fun x : ℝ × ℝ => V x.1) x :=
        ((contDiffAt_tangentCoord (hb _) (hCD _ hx.1)).snd.differentiableAt (by simp)).comp x
          differentiableAt_fst
      exact (differentiableAt_snd.smul (h1.add ((show DifferentiableAt ℝ
        (fun x : ℝ × ℝ => l ^ 2 * ρ' x.1) x by simp only [ρ']; fun_prop).smul_const u))).sub h2)
  set θ : ℝ × E × E × E := (l, u, v, e)
  have hθball : θ ∈ Metric.ball 0 ε := by
    simp only [Metric.mem_ball, dist_zero_right] at hu hv he
    simp only [θ, Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
      abs_of_pos hl, l] at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨hθP, hθ⟩ := hball hθball
  refine ⟨θ, hθP, hθ, fun s hs => ?_⟩
  set G : ℝ → TangentBundle I M := fun t => bandPush I W β a b (θ, t)
  obtain ⟨hsrc, hcs⟩ := tangentCoord_bandPush (a := a) hβ01 hdom hθ (hCD s hs)
  have hcs1 : extChartAt I c (G s).proj = p s + l ^ 2 • (W.direction + (v + phaseSin a s • u)) := by
    simpa [tangentCoord, hone s hs, PushWindow.shift, θ, p, G, c] using congrArg Prod.fst hcs
  refine ⟨?_, fun t hst => ?_⟩
  · have hG : ContMDiffAt 𝓘(ℝ) I.tangent ∞ G s :=
      ((contMDiffOn_bandPush hβ01 hdom hb hβ).contMDiffAt
        (((isOpen_bandParams W).prod isOpen_univ).mem_nhds
          (show (θ, s) ∈ _ from ⟨hθ, trivial⟩))).comp s
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
    have hvel : deriv (extChartAt I c ∘ fun t => (G t).proj) s =
        deriv p s + (l ^ 2 * ρ' s) • u := by
      have hev : (extChartAt I c ∘ fun t => (G t).proj) =ᶠ[𝓝 s]
          fun t => p t + l ^ 2 • (W.direction + (v + phaseSin a t • u)) := by
        filter_upwards [hC.mem_nhds hs] with t ht
        simpa [tangentCoord, hone t ht, PushWindow.shift, θ, p, G, c] using
          congrArg Prod.fst (tangentCoord_bandPush (a := a) hβ01 hdom hθ (hCD t ht)).2
      rw [hev.deriv_eq]
      have := (((hp s (hCD s hs)).differentiableAt (by simp)).hasDerivAt).add
        (((((hρ' s).smul_const u).const_add v).const_add W.direction).const_smul (l ^ 2))
      exact this.deriv.trans (by rw [smul_smul])
    have hsnd : (tangentCoord I c (G s)).2 = V s + e := by
      rw [hcs]; simp [hone s hs, θ, V, c]
    rw [← linearIndependent_extChartAt_pair_iff hsrc, mfderiv_extChartAt_curveVelocity (I := I)
      ((contMDiffAt_proj_comp hG).mdifferentiableAt (by simp)) hsrc, hvel,
      show mfderiv I 𝓘(ℝ, E) (extChartAt I c) (G s).proj (G s).2 = V s + e from hsnd]
    refine (LinearIndependent.pair_iff' fun h0 => hu' (.inl ⟨s, hs, ?_⟩)).2 fun m hm =>
      he' ⟨(s, m), ⟨hs, trivial⟩, sub_eq_iff_eq_add'.2 hm⟩
    rw [eq_neg_iff_add_eq_zero.symm] at h0
    simp only [f₁, h0, smul_neg, neg_neg, smul_smul]
    rw [inv_mul_cancel₀ (mul_ne_zero hl2 (hρ0 s hs)), one_smul]
  · have htD : t ∈ D := proj_mem_source_of_bandPush hdom (hst ▸ hsrc)
    have hct : extChartAt I c (G t).proj =
        p t + β t • l ^ 2 • (W.direction + (v + phaseSin a t • u)) := by
      simpa [tangentCoord, PushWindow.shift, θ, p, G, c] using
        congrArg Prod.fst (tangentCoord_bandPush (a := a) hβ01 hdom hθ htD).2
    have key := hcs1.symm.trans ((congrArg (extChartAt I c) hst).trans hct)
    by_cases h1 : β t = 1
    · rw [h1, one_smul] at key
      by_cases hρ : phaseSin a s = phaseSin a t
      · exact exists_int_of_phaseSin_eq hr (hsupp s (by simp [hone s hs]))
          (hsupp t (by simp [h1])) hρ
      · refine absurd (.inr ⟨(s, t), ⟨hs, htD, hρ⟩, ?_⟩) hu'
        have h2 : p s - p t = -((l ^ 2 * (phaseSin a s - phaseSin a t)) • u) := by
          have : p s = p t + l ^ 2 • (W.direction + (v + phaseSin a t • u)) -
              l ^ 2 • (W.direction + (v + phaseSin a s • u)) := eq_sub_of_add_eq key
          rw [this]; module
        simp only [f₂, h2, smul_neg, neg_neg, smul_smul]
        rw [inv_mul_cancel₀ (mul_ne_zero hl2 (sub_ne_zero.2 hρ)), one_smul]
    · refine absurd ⟨(s, t), ⟨hs, htD, h1⟩, ?_⟩ hv'
      have h2 : p t - p s + (β t * l ^ 2 * phaseSin a t) • u - (l ^ 2 * phaseSin a s) • u =
          ((1 - β t) * l ^ 2) • (W.direction + v) := by
        have : p s = p t + β t • l ^ 2 • (W.direction + (v + phaseSin a t • u)) -
            l ^ 2 • (W.direction + (v + phaseSin a s • u)) := eq_sub_of_add_eq key
        rw [this]; module
      simp only [f₃, h2, smul_smul]
      rw [inv_mul_cancel₀ (mul_ne_zero (sub_ne_zero.2 (Ne.symm h1)) hl2), one_smul,
        add_sub_cancel_left]

variable [T2Space M] {x₀ : M} {g : FundamentalGroup M x₀}

/-- One push: it keeps an open condition, the band conditions on a compact set and the class of the
curve, and adds a core. -/
lemma exists_band_step (hE : Module.finrank ℝ E = 3) (W : PushWindow I M)
    (hb : ContMDiff 𝓘(ℝ) I.tangent ∞ b) (hper : Periodic b 1) {r : ℝ} (hr0 : 0 < r)
    (hr : 2 * r ≤ 1 / 4) (hval : ∀ t ∈ periodicInterval a (2 * r), (b t).proj ∈ W.dom)
    {K : Set ℝ} (hK : IsCompact K) (hKb : IsBandOn (fun _ : Fin 1 => b) K)
    {O : Set (ℝ × M)} (hO : IsOpen O) (hbO : ∀ t ∈ Icc (0 : ℝ) 1, (t, (b t).proj) ∈ O)
    (hg : LoopRepresents (fun t => (b t).proj) g) :
    ∃ b' : ℝ → TangentBundle I M, ContMDiff 𝓘(ℝ) I.tangent ∞ b' ∧ Periodic b' 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (t, (b' t).proj) ∈ O) ∧
      IsBandOn (fun _ : Fin 1 => b') (K ∪ {t | |Real.sin (Real.pi * (t - a))| < r}) ∧
      LoopRepresents (fun t => (b' t).proj) g := by
  set β : ℝ → ℝ := fun t => squareBump 0 a r hr0 (0, t)
  have hβ : ContDiff ℝ ∞ β :=
    (contDiff_squareBump hr0).comp (contDiff_const.prodMk contDiff_id)
  have hβ01 : ∀ t, β t ∈ Icc (0 : ℝ) 1 := fun t => squareBump_mem_Icc hr0 _
  have hts : tsupport β ⊆ periodicInterval a (2 * r) := by
    refine closure_minimal (fun t ht => (tsupport_squareBump_subset hr0
      (subset_closure (show (0, t) ∈ support (squareBump 0 a r hr0) from ht))).2)
      (isClosed_le (by fun_prop) continuous_const)
  have hdom : ∀ t ∈ tsupport β, (b t).proj ∈ W.dom := fun t ht => hval t (hts ht)
  have hsm := contMDiffOn_bandPush (a := a) hβ01 hdom hb hβ
  have hβper : Periodic β 1 := periodic_squareBump hr0 0
  have h0 : ∀ t, bandPush I W β a b (0, t) = b t := bandPush_zero hdom
  have hband := eventually_isBandOn (G := fun _ : Fin 1 => bandPush I W β a b) (θ₀ := 0)
    (isOpen_bandParams W) (fun _ => hsm) (fun _ θ _ => bandPush_periodic hper hβper θ)
    (zero_mem_bandParams W) hK (by simpa only [h0] using hKb)
  have hopen : ∀ᶠ θ in 𝓝 (0 : ℝ × E × E × E), ∀ t ∈ Icc (0 : ℝ) 1,
      (t, (bandPush I W β a b (θ, t)).proj) ∈ O := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    exact (continuous_snd.continuousAt.prodMk (contMDiffAt_proj_comp (hsm.contMDiffAt
      (((isOpen_bandParams W).prod isOpen_univ).mem_nhds
        (show ((0 : ℝ × E × E × E), t) ∈ _ from ⟨zero_mem_bandParams W, trivial⟩)))).continuousAt)
      |>.eventually_mem (hO.mem_nhds (by simpa [h0] using hbO t ht))
  obtain ⟨θ, ⟨hθb, hθO⟩, hθ, hcore⟩ := exists_bandPush_core hE hb hβ hβ01 hdom hr
    (fun t ht => hts (subset_closure ht)) (C := {t | |Real.sin (Real.pi * (t - a))| < r})
    (isOpen_lt (by fun_prop) continuous_const)
    (fun t ht => squareBump_eq_one hr0 ⟨by simpa using hr0.le, ht.le⟩) (inter_mem hband hopen)
  refine ⟨fun t => bandPush I W β a b (θ, t), hsm.comp_contMDiff
    (contDiff_const.prodMk contDiff_id).contMDiff fun t => ⟨hθ, trivial⟩,
    bandPush_periodic hper hβper θ, hθO, ⟨fun i t ht => ?_, fun i j s hs t ht e => ?_⟩, ?_⟩
  · rcases ht with ht | ht
    exacts [hθb.independent i t ht, (hcore t ht).1]
  · refine ⟨Subsingleton.elim _ _, ?_⟩
    rcases hs with hs | hs
    · rcases ht with ht | ht
      · exact (hθb.injective i j s hs t ht e).2
      · obtain ⟨k, hk⟩ := (hcore t ht).2 s e.symm
        exact ⟨-k, by push_cast; linarith⟩
    · exact (hcore s hs).2 t e
  · have hmem : ∀ p : ℝ × ℝ, (projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) • θ ∈ bandParams W := fun p =>
      smul_mem_bandParams hθ (projIcc (0 : ℝ) 1 zero_le_one p.1).2.1
        (projIcc (0 : ℝ) 1 zero_le_one p.1).2.2
    let F : C(ℝ × ℝ, M) :=
      ⟨fun p => (bandPush I W β a b ((projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) • θ, p.2)).proj,
        (FiberBundle.continuous_proj E _).comp (hsm.continuousOn.comp_continuous (by fun_prop)
          fun p => ⟨hmem p, trivial⟩)⟩
    have := LoopRepresents.of_homotopy (H := F)
      (fun s t => congrArg TotalSpace.proj (bandPush_periodic hper hβper _ t)) (g := g)
      (by simpa [F, h0] using hg)
    simpa [F] using this

/-- Every element of the fundamental group of a three-manifold, possibly with boundary, is
represented by a framed knot. -/
theorem exists_knot_loopRepresents (hE : Module.finrank ℝ E = 3) (x₀ : M)
    (g : FundamentalGroup M x₀) :
    ∃ K : FramedLink I M, K.numComponents = 1 ∧ ∀ i, LoopRepresents (K.curve i) g := by
  classical
  obtain ⟨f, hf, hfper, hfg⟩ := exists_smooth_loopRepresents (I := I) g
  set b₀ : ℝ → TangentBundle I M := fun t => zeroSection E (TangentSpace I) (f t)
  have hb₀ : ContMDiff 𝓘(ℝ) I.tangent ∞ b₀ := (Bundle.contMDiff_zeroSection ℝ _).comp hf
  have hspot : ∀ x : ℝ, ∃ (W : PushWindow I M) (r : ℝ), 0 < r ∧ 2 * r ≤ 1 / 4 ∧
      ∀ t ∈ periodicInterval x (2 * r), (b₀ t).proj ∈ W.dom := by
    intro x
    obtain ⟨W, hW⟩ := exists_pushWindow (I := I) (f x)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hf.continuous.continuousAt.preimage_mem_nhds
      (W.isOpen_dom.mem_nhds (show f x ∈ W.dom from hW ▸ W.centre_mem_dom)))
    refine ⟨W, min δ (1 / 4) / 4, by positivity, by linarith [min_le_right δ (1 / 4)],
      fun t ht => ?_⟩
    obtain ⟨k, hk⟩ := exists_int_abs_sub_le ht
    have := hball (show t - k ∈ Metric.ball x δ by
      rw [Metric.mem_ball, Real.dist_eq]; linarith [min_le_left δ (1 / 4)])
    have e : f (t - k) = f t := by simpa using hfper.sub_int_mul_eq (x := t) k
    simpa [b₀, e] using this
  choose W r hr0 hr hval using hspot
  obtain ⟨all, hall⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_finite_subcover
    (fun x => {t | |Real.sin (Real.pi * (t - x))| < r x / 2})
    (fun x => isOpen_lt (by fun_prop) continuous_const)
    fun t _ => mem_iUnion.2 ⟨t, by simp [half_pos (hr0 t)]⟩
  let core : ℝ → Set ℝ := fun x => periodicInterval x (r x / 2) ∩ Icc 0 1
  have hcore : ∀ x, IsCompact (core x) := fun x =>
    isCompact_Icc.inter_left (isClosed_le (by fun_prop) continuous_const)
  let O : Set (ℝ × M) :=
    ⋂ x ∈ all, {y | y.1 ∉ periodicInterval x (2 * r x) ∨ y.2 ∈ (W x).dom}
  have hO : IsOpen O := isOpen_biInter_finset fun x _ =>
    ((isClosed_le (by fun_prop) continuous_const).isOpen_compl.preimage continuous_fst).union
      ((W x).isOpen_dom.preimage continuous_snd)
  have key : ∀ part ⊆ all, ∃ b : ℝ → TangentBundle I M, ContMDiff 𝓘(ℝ) I.tangent ∞ b ∧
      Periodic b 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, (t, (b t).proj) ∈ O) ∧
      IsBandOn (fun _ : Fin 1 => b) (⋃ x ∈ part, core x) ∧
      LoopRepresents (fun t => (b t).proj) g := by
    intro part
    induction part using Finset.induction_on with
    | empty =>
      refine fun _ => ⟨b₀, hb₀, fun t => by simp only [b₀, hfper t],
        fun t _ => mem_iInter₂.2 fun x _ => ?_, ⟨by simp, by simp⟩, hfg⟩
      by_cases ht : t ∈ periodicInterval x (2 * r x)
      exacts [.inr (hval x t ht), .inl ht]
    | insert x part _ ih =>
      intro hsub
      obtain ⟨hx, hpart⟩ := Finset.insert_subset_iff.1 hsub
      obtain ⟨b, hb, hper, hbO, hband, hg⟩ := ih hpart
      have hvalid : ∀ t ∈ periodicInterval x (2 * r x), (b t).proj ∈ (W x).dom := fun t ht => by
        have ht' : Int.fract t ∈ periodicInterval x (2 * r x) := by
          rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg]
          exact (add_intCast_mem_periodicInterval _).2 ht
        have e : b (Int.fract t) = b t := by
          have := hper.sub_int_mul_eq (x := t) ⌊t⌋
          rw [mul_one] at this
          rw [Int.fract, this]
        exact e ▸ (mem_iInter₂.1 (hbO _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩) x hx
          ).resolve_left (not_not.2 ht')
      obtain ⟨b', hb', hper', hbO', hband', hg'⟩ := exists_band_step (a := x) hE (W x) hb hper
        (hr0 x) (hr x) hvalid (part.isCompact_biUnion fun y _ => hcore y) hband hO hbO hg
      refine ⟨b', hb', hper', hbO', hband'.mono ?_, hg'⟩
      rw [Finset.set_biUnion_insert, union_comm]
      exact union_subset_union_right _ fun t ht => lt_of_le_of_lt ht.1 (half_lt_self (hr0 x))
  obtain ⟨b, hb, hper, -, hband, hg'⟩ := key all subset_rfl
  refine ⟨⟨1, fun _ => b, IsBandOn.isFramedLinkBand (fun _ => hb) (fun _ => hper)
    (hband.mono fun t ht => ?_)⟩, rfl, fun _ => hg'⟩
  obtain ⟨x, hx, hx'⟩ := mem_iUnion₂.1 (hall ht)
  exact mem_iUnion₂.2 ⟨x, hx, le_of_lt (α := ℝ) hx', ht⟩

end Canon.Skein
