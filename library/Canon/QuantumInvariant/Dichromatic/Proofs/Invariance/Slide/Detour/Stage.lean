import Canon.Other.Proofs.Lemmas.Knot.Isotopy.FramedExtension
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Site

/-!
# The stages of a detour

At a site the first component may carry the graph of any profile and the second any of the
lowered circles, with framings turned upwards by any shares.  Stages along a smooth path of
these data are isotopic.

## Main definitions

* `HandleCalculus.Detour.IsSite.stage`: the framed link of these data.

## Main results

* `HandleCalculus.Detour.IsSite.isIsotopicVia_stage`: stages along a path are isotopic.
-/

noncomputable section

open Set Filter Real Canon Function
open scoped ContDiff Topology

namespace HandleCalculus.Detour

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Model := (ℝ × ℝ) × ℝ

namespace IsSite

variable {U : SpatialFramedLink} {i j : Fin U.numComponents} {η δ : ℝ} {q : Model → E3}
  (hs : IsSite U i j η δ q)
include hs

/-- The graph of a profile lies in the box over the window. -/
theorem mem_box_graph {f : ℝ → ℝ} (hf : Profile f) {x : ℝ} (hx : |x| < 5) :
    (((x, f x), 0) : Model) ∈ box η δ :=
  hs.chart.mem_box_plane (hf.one_lt x).le hx (hf.abs_lt x)

/-- The lowered circles lie in the box. -/
theorem circlePoint_mem {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (t : ℝ) : circlePoint δ τ t ∈ box η δ := by
  have hc := abs_cos_le_one (2 * π * t)
  have hn := abs_sin_le_one (2 * π * t)
  have h1 : (0 : ℝ) ≤ 1 + τ := by linarith [hτ.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 1 - η < ((1 + τ) * cos _) ^ 2 + ((1 + τ) * sin _) ^ 2
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
    nlinarith [hs.chart.η_pos, hτ.1]
  · show |(1 + τ) * cos _| < 5
    rw [abs_mul, abs_of_nonneg h1]
    nlinarith [hτ.2, abs_nonneg (cos (2 * π * t))]
  · show |(1 + τ) * sin _| < 5
    rw [abs_mul, abs_of_nonneg h1]
    nlinarith [hτ.2, abs_nonneg (sin (2 * π * t))]
  · show |-(τ * δ / 2)| < δ
    rw [abs_neg, abs_of_nonneg (by nlinarith [hτ.1, hs.chart.δ_pos])]
    nlinarith [hτ.2, hs.chart.δ_pos]

/-- In the window the graph of `-3` is the component. -/
theorem line_windowX {t : ℝ} (ht : |windowX t| < 5) :
    U.curve i t = q ((windowX t, -3), 0) ∧
      U.framing i t = fderiv ℝ q ((windowX t, -3), 0) ((0, 1 / 8), 0) := by
  have e : t = windowX t / (32 * π) + (round t : ℤ) := by
    rw [windowX, mul_div_cancel_left₀ _ (by positivity), sub_add_cancel]
  have hc := (U.periodic i).int_mul (round t) (windowX t / (32 * π))
  have hv := (U.isFraming i).periodic.int_mul (round t) (windowX t / (32 * π))
  rw [mul_one, ← e] at hc hv
  rw [hc, hv]
  exact hs.line _ ht

/-- Far out in the window the graph of a profile is the component. -/
theorem lineCurve_eq {f : ℝ → ℝ} (hf : Profile f) {t : ℝ} (ht : (24 / 5) < |windowX t|) :
    lineCurve q (U.curve i) f t = U.curve i t := by
  rw [lineCurve]
  split_ifs with h
  · rw [hf.eq_of_large _ (by nlinarith [sq_abs (windowX t)]), ← (hs.line_windowX h).1]
  · rfl

/-- Far out in the window the field along the graph is the framing. -/
theorem lineField_eq {f : ℝ → ℝ} (hf : Profile f) (σ : ℝ) {t : ℝ}
    (ht : (24 / 5) < |windowX t|) :
    lineField q (U.framing i) f σ t = U.framing i t := by
  rw [lineField]
  split_ifs with h
  · rw [hf.eq_of_large _ (by nlinarith [sq_abs (windowX t)]), lineVector,
      turnShare_of_large (by nlinarith [sq_abs (windowX t)]), mul_zero, sub_zero,
      ← (hs.line_windowX h).2]
  · rfl

/-- The line with its planar field is the component. -/
theorem lineCurve_line : lineCurve q (U.curve i) (fun _ => -3) = U.curve i ∧
    lineField q (U.framing i) (fun _ => -3) 0 = U.framing i := by
  refine ⟨funext fun t => ?_, funext fun t => ?_⟩
  · rw [lineCurve]
    split_ifs with h
    exacts [(hs.line_windowX h).1.symm, rfl]
  · rw [lineField]
    split_ifs with h
    · rw [(hs.line_windowX h).2, lineVector]
      simp
    · rfl

/-- The circle at the share zero is the component. -/
theorem circleCurve_zero : circleCurve q δ 0 = U.curve j ∧ circleField q δ 0 = U.framing j :=
  ⟨funext fun t => by rw [(hs.circle t).1]; simp [circleCurve, circlePoint],
    funext fun t => by
      rw [(hs.circle t).2]
      simp [circleField, circlePoint, circleVector, div_eq_inv_mul]⟩

/-- The velocity of the graph in the window. -/
theorem hasDerivAt_lineCurve {f : ℝ → ℝ} (hf : Profile f) {t : ℝ} (ht : |windowX t| < 5) :
    HasDerivAt (lineCurve q (U.curve i) f)
      (fderiv ℝ q ((windowX t, f (windowX t)), 0)
        ((32 * π, deriv f (windowX t) * (32 * π)), 0)) t := by
  have hev : lineCurve q (U.curve i) f =ᶠ[𝓝 t] fun s =>
      q ((32 * π * (s - round t), f (32 * π * (s - round t))), 0) := by
    filter_upwards [eventually_windowX ht] with s hs'
    rw [lineCurve, if_pos hs'.2, hs'.1]
  have h1 : HasDerivAt (fun s : ℝ => 32 * π * (s - round t)) (32 * π) t := by
    simpa using ((hasDerivAt_id' t).sub_const (round t : ℝ)).const_mul (32 * π)
  have h2 := (hf.contDiff.differentiable (by simp) _).hasDerivAt.comp t h1
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  exact (hs.chart.hasFDerivAt (hs.mem_box_graph hf ht)).comp_hasDerivAt_of_eq t
    ((h1.prodMk h2).prodMk (hasDerivAt_const t (0 : ℝ))) (by rw [windowX])

/-- The velocity of a lowered circle. -/
theorem hasDerivAt_circleCurve {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (circleCurve q δ τ)
      (fderiv ℝ q (circlePoint δ τ t) (((1 + τ) * (-sin (2 * π * t) * (2 * π)),
        (1 + τ) * (cos (2 * π * t) * (2 * π))), 0)) t := by
  have h : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * π)
  exact (hs.chart.hasFDerivAt (hs.circlePoint_mem hτ t)).comp_hasDerivAt_of_eq t
    (((h.cos.const_mul _).prodMk (h.sin.const_mul _)).prodMk (hasDerivAt_const t _)) rfl

/-- A family of graphs is smooth. -/
theorem contDiff_lineCurve {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (uncurry F))
    (hP : ∀ u, Profile (F u)) :
    ContDiff ℝ ∞ (uncurry fun u => lineCurve q (U.curve i) (F u)) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases lt_or_ge |windowX z.2| 5 with h | h
  · have hev : (uncurry fun u => lineCurve q (U.curve i) (F u)) =ᶠ[𝓝 z] fun y : ℝ × ℝ =>
        q ((32 * π * (y.2 - round z.2), F y.1 (32 * π * (y.2 - round z.2))), 0) := by
      filter_upwards [continuous_snd.continuousAt.eventually (eventually_windowX h)] with y hy
      show lineCurve q (U.curve i) (F y.1) y.2 = _
      rw [lineCurve, if_pos hy.2, hy.1]
    have hin : ContDiff ℝ ∞ fun y : ℝ × ℝ =>
        (((32 * π * (y.2 - round z.2), F y.1 (32 * π * (y.2 - round z.2))), 0) : Model) :=
      ((contDiff_const.mul (contDiff_snd.sub contDiff_const)).prodMk (hF.comp
        (contDiff_fst.prodMk (contDiff_const.mul (contDiff_snd.sub contDiff_const))))).prodMk
          contDiff_const
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact (hs.chart.contDiffOn.contDiffAt
      ((isOpen_box η δ).mem_nhds (hs.mem_box_graph (hP z.1) h))).comp z hin.contDiffAt
  · refine ((U.smooth i).comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      (eventually_lt_abs_windowX (show (24 / 5 : ℝ) < |windowX z.2| by linarith))] with y hy
    exact hs.lineCurve_eq (hP y.1) hy

/-- A family of fields along graphs is smooth. -/
theorem contDiff_lineField {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (uncurry F))
    (hP : ∀ u, Profile (F u)) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ (uncurry fun u => lineField q (U.framing i) (F u) (σ u)) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases lt_or_ge |windowX z.2| 5 with h | h
  · have hx : ContDiff ℝ ∞ fun y : ℝ × ℝ => 32 * π * (y.2 - round z.2) :=
      contDiff_const.mul (contDiff_snd.sub contDiff_const)
    have hev : (uncurry fun u => lineField q (U.framing i) (F u) (σ u)) =ᶠ[𝓝 z] fun y : ℝ × ℝ =>
        fderiv ℝ q ((32 * π * (y.2 - round z.2), F y.1 (32 * π * (y.2 - round z.2))), 0)
          (lineVector (σ y.1) (32 * π * (y.2 - round z.2))) := by
      filter_upwards [continuous_snd.continuousAt.eventually (eventually_windowX h)] with y hy
      show lineField q (U.framing i) (F y.1) (σ y.1) y.2 = _
      rw [lineField, if_pos hy.2, hy.1]
    have hin : ContDiff ℝ ∞ fun y : ℝ × ℝ =>
        (((32 * π * (y.2 - round z.2), F y.1 (32 * π * (y.2 - round z.2))), 0) : Model) :=
      (hx.prodMk (hF.comp (contDiff_fst.prodMk hx))).prodMk contDiff_const
    have hs' := (hσ.comp (contDiff_fst (F := ℝ))).mul (contDiff_turnShare.comp hx)
    have hvec : ContDiff ℝ ∞ fun y : ℝ × ℝ =>
        lineVector (σ y.1) (32 * π * (y.2 - round z.2)) :=
      (contDiff_const.prodMk ((contDiff_const.sub hs').div_const _)).prodMk hs'
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact (((hs.chart.contDiffOn.fderiv_of_isOpen (isOpen_box η δ) (m := ∞) le_rfl).contDiffAt
      ((isOpen_box η δ).mem_nhds (hs.mem_box_graph (hP z.1) h))).comp z
        hin.contDiffAt).clm_apply hvec.contDiffAt
  · refine ((U.isFraming i).smooth.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      (eventually_lt_abs_windowX (show (24 / 5 : ℝ) < |windowX z.2| by linarith))] with y hy
    exact hs.lineField_eq (hP y.1) (σ y.1) hy

/-- A family of lowered circles is smooth. -/
theorem contDiff_circleCurve {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτI : ∀ u, τ u ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (uncurry fun u => circleCurve q δ (τ u)) ∧
      ContDiff ℝ ∞ (uncurry fun u => circleField q δ (τ u)) := by
  have hτ' : ContDiff ℝ ∞ fun y : ℝ × ℝ => τ y.1 := hτ.comp contDiff_fst
  have hp : ContDiff ℝ ∞ fun y : ℝ × ℝ => circlePoint δ (τ y.1) y.2 := by
    unfold circlePoint
    fun_prop
  have hv : ContDiff ℝ ∞ fun y : ℝ × ℝ => circleVector (τ y.1) y.2 := by
    unfold circleVector
    fun_prop
  have hmaps : ∀ y : ℝ × ℝ, circlePoint δ (τ y.1) y.2 ∈ box η δ := fun y =>
    hs.circlePoint_mem (hτI y.1) y.2
  exact ⟨hs.chart.contDiffOn.comp_contDiff hp hmaps,
    ((hs.chart.contDiffOn.fderiv_of_isOpen (isOpen_box η δ) (m := ∞) le_rfl).comp_contDiff hp
      hmaps).clm_apply hv⟩

/-- The field along a lowered circle frames it. -/
theorem isFraming_circle {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsFraming (circleCurve q δ τ) (circleField q δ τ) := by
  have hsm := (hs.contDiff_circleCurve (τ := fun _ => τ) contDiff_const fun _ => hτ).2.comp
    ((contDiff_const (c := (0 : ℝ))).prodMk (contDiff_id (𝕜 := ℝ) (E := ℝ)))
  simp only [Function.comp_def, uncurry, id] at hsm
  refine ⟨hsm, fun t => ?_, fun t c e => ?_⟩
  · simp only [circleField, circlePoint, circleVector, mul_add, mul_one, cos_add_two_pi,
      sin_add_two_pi]
  · rw [(hs.hasDerivAt_circleCurve hτ t).deriv, circleField, ← map_smul] at e
    have e' := hs.chart.fderiv_injective _ (hs.circlePoint_mem hτ t) e
    have e1 := congrArg (fun p : Model => p.1.1) e'
    have e2 := congrArg (fun p : Model => p.1.2) e'
    have e3 := congrArg (fun p : Model => p.2) e'
    simp only [circleVector, Prod.smul_mk, smul_eq_mul, mul_zero] at e1 e2 e3
    subst e3
    have : (1 : ℝ) / 8 = 0 := by
      linear_combination cos (2 * π * t) * e1 + sin (2 * π * t) * e2 -
        (1 / 8 : ℝ) * sin_sq_add_cos_sq (2 * π * t)
    norm_num at this

/-- The field along the graph of a profile frames it. -/
theorem isFraming_line {f : ℝ → ℝ} (hf : Profile f) (σ : ℝ) :
    IsFraming (lineCurve q (U.curve i) f) (lineField q (U.framing i) f σ) := by
  refine ⟨(hs.contDiff_lineField (F := fun _ => f) (σ := fun _ => σ)
    (hf.contDiff.comp contDiff_snd) (fun _ => hf) contDiff_const).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id), fun t => ?_, fun t c e => ?_⟩
  · rw [lineField, lineField, windowX_periodic t, (U.isFraming i).periodic t]
  rcases lt_or_ge |windowX t| 5 with h | h
  · rw [(hs.hasDerivAt_lineCurve hf h).deriv, lineField, if_pos h, ← map_smul] at e
    have e' := hs.chart.fderiv_injective _ (hs.mem_box_graph hf h) e
    have e1 := congrArg (fun p : Model => p.1.1) e'
    have e2 := congrArg (fun p : Model => p.1.2) e'
    have e3 := congrArg (fun p : Model => p.2) e'
    simp only [lineVector, Prod.smul_mk, smul_eq_mul, mul_zero] at e1 e2 e3
    rcases mul_eq_zero.1 e1.symm with hc | hc
    · subst hc
      linarith
    · exact absurd hc (by positivity)
  · rw [hs.lineField_eq hf σ (by linarith), EventuallyEq.deriv_eq
      (f₁ := lineCurve q (U.curve i) f) (f := U.curve i)
      ((eventually_lt_abs_windowX (show (24 / 5 : ℝ) < |windowX t| by linarith)).mono
        fun y hy => hs.lineCurve_eq hf hy)] at e
    exact (U.isFraming i).ne_smul_deriv t c e

/-- The curves of a stage. -/
def stageCurve (_ : IsSite U i j η δ q) (f : ℝ → ℝ) (τ : ℝ) : Fin U.numComponents → ℝ → E3 :=
  update (update U.curve i (lineCurve q (U.curve i) f)) j (circleCurve q δ τ)

/-- The fields of a stage. -/
def stageField (_ : IsSite U i j η δ q) (f : ℝ → ℝ) (σ τ : ℝ) :
    Fin U.numComponents → ℝ → E3 :=
  update (update U.framing i (lineField q (U.framing i) f σ)) j (circleField q δ τ)

/-- The first component of a stage carries the graph. -/
theorem stageCurve_line (f : ℝ → ℝ) (τ : ℝ) :
    hs.stageCurve f τ i = lineCurve q (U.curve i) f := by
  rw [stageCurve, update_of_ne hs.ne, update_self]

/-- The second component of a stage is the lowered circle. -/
theorem stageCurve_circle (f : ℝ → ℝ) (τ : ℝ) : hs.stageCurve f τ j = circleCurve q δ τ := by
  rw [stageCurve, update_self]

/-- The other components of a stage are kept. -/
theorem stageCurve_of_ne (f : ℝ → ℝ) (τ : ℝ) {l : Fin U.numComponents} (hi : l ≠ i) (hj : l ≠ j) :
    hs.stageCurve f τ l = U.curve l := by
  rw [stageCurve, update_of_ne hj, update_of_ne hi]

/-- The first field of a stage. -/
theorem stageField_line (f : ℝ → ℝ) (σ τ : ℝ) :
    hs.stageField f σ τ i = lineField q (U.framing i) f σ := by
  rw [stageField, update_of_ne hs.ne, update_self]

/-- The second field of a stage. -/
theorem stageField_circle (f : ℝ → ℝ) (σ τ : ℝ) :
    hs.stageField f σ τ j = circleField q δ τ := by
  rw [stageField, update_self]

/-- The other fields of a stage. -/
theorem stageField_of_ne (f : ℝ → ℝ) (σ τ : ℝ) {l : Fin U.numComponents} (hi : l ≠ i)
    (hj : l ≠ j) : hs.stageField f σ τ l = U.framing l := by
  rw [stageField, update_of_ne hj, update_of_ne hi]

/-- A point of the graph lies over the window, or is a point of the component off the box. -/
theorem lineCurve_cases (f : ℝ → ℝ) (s : ℝ) :
    (|windowX s| < 5 ∧ lineCurve q (U.curve i) f s = q ((windowX s, f (windowX s)), 0)) ∨
      (lineCurve q (U.curve i) f s = U.curve i s ∧ U.curve i s ∉ q '' box η δ) := by
  rw [lineCurve]
  split_ifs with h
  · exact .inl ⟨h, rfl⟩
  · exact .inr ⟨rfl, fun hm => h (hs.window s hm)⟩

/-- The curves of a stage at one share of the circle miss each other. -/
theorem stageCurve_eq_imp {f : ℝ → ℝ} (hf : Profile f) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (a b : Fin U.numComponents) (s t : ℝ) (h : hs.stageCurve f τ a s = hs.stageCurve f τ b t) :
    a = b ∧ ∃ k : ℤ, t = s + k := by
  have hline := hs.lineCurve_cases f
  have hlc : ∀ s t, lineCurve q (U.curve i) f s ≠ circleCurve q δ τ t := fun s t e => by
    have hm : circleCurve q δ τ t ∈ q '' box η δ := ⟨_, hs.circlePoint_mem hτ t, rfl⟩
    rcases hline s with ⟨hw, e'⟩ | ⟨e', hn⟩
    · rw [e'] at e
      have hp := hs.chart.injOn (hs.mem_box_graph hf hw) (hs.circlePoint_mem hτ t) e
      simp only [circlePoint, Prod.mk.injEq] at hp
      obtain ⟨⟨hx, hy⟩, hz⟩ := hp
      have hτ0 : τ = 0 := by nlinarith [hs.chart.δ_pos, hτ.1]
      subst hτ0
      have := hf.one_lt (windowX s)
      rw [hy, hx] at this
      nlinarith [sin_sq_add_cos_sq (2 * π * t)]
    · exact hn (by rw [← e', e]; exact hm)
  have hlo : ∀ l, l ≠ i → l ≠ j → ∀ s t, lineCurve q (U.curve i) f s ≠ U.curve l t :=
    fun l hi hj s t e => by
      rcases hline s with ⟨hw, e'⟩ | ⟨e', -⟩
      · exact hs.others l hi hj t ⟨_, hs.mem_box_graph hf hw, e'.symm.trans e⟩
      · exact hi (U.eq_imp i l s t (e'.symm.trans e)).1.symm
  have hco : ∀ l, l ≠ i → l ≠ j → ∀ s t, circleCurve q δ τ s ≠ U.curve l t :=
    fun l hi hj s t e => hs.others l hi hj t ⟨_, hs.circlePoint_mem hτ s, e⟩
  rcases eq_or_ne a j with ha | ha
  · subst ha
    rcases eq_or_ne b a with hb | hb
    · subst hb
      rw [hs.stageCurve_circle] at h
      have hp := hs.chart.injOn (hs.circlePoint_mem hτ s) (hs.circlePoint_mem hτ t) h
      simp only [circlePoint, Prod.mk.injEq, and_true] at hp
      have h1 : (1 + τ) ≠ 0 := by linarith [hτ.1]
      refine U.eq_imp b b s t ?_
      rw [(hs.circle s).1, (hs.circle t).1, mul_left_cancel₀ h1 hp.1, mul_left_cancel₀ h1 hp.2]
    rcases eq_or_ne b i with hbi | hbi
    · subst hbi
      rw [hs.stageCurve_circle, hs.stageCurve_line] at h
      exact absurd h.symm (hlc t s)
    · rw [hs.stageCurve_circle, hs.stageCurve_of_ne f τ hbi hb] at h
      exact absurd h (hco b hbi hb s t)
  rcases eq_or_ne a i with hai | hai
  · subst hai
    rcases eq_or_ne b a with hb | hb
    · subst hb
      rw [hs.stageCurve_line] at h
      refine ⟨rfl, ?_⟩
      rcases hline s with ⟨hw, e⟩ | ⟨e, hn⟩ <;> rcases hline t with ⟨hw', e'⟩ | ⟨e', hn'⟩ <;>
        rw [e, e'] at h
      · exact exists_int_of_windowX_eq (Prod.mk.injEq .. ▸ (Prod.mk.injEq .. ▸
          hs.chart.injOn (hs.mem_box_graph hf hw) (hs.mem_box_graph hf hw') h).1).1
      · exact absurd ⟨_, hs.mem_box_graph hf hw, h⟩ hn'
      · exact absurd ⟨_, hs.mem_box_graph hf hw', h.symm⟩ hn
      · exact (U.eq_imp _ _ s t h).2
    rcases eq_or_ne b j with hbj | hbj
    · subst hbj
      rw [hs.stageCurve_line, hs.stageCurve_circle] at h
      exact absurd h (hlc s t)
    · rw [hs.stageCurve_line, hs.stageCurve_of_ne f τ hb hbj] at h
      exact absurd h (hlo b hb hbj s t)
  rw [hs.stageCurve_of_ne f τ hai ha] at h
  rcases eq_or_ne b j with hbj | hbj
  · subst hbj
    rw [hs.stageCurve_circle] at h
    exact absurd h.symm (hco a hai ha t s)
  rcases eq_or_ne b i with hbi | hbi
  · subst hbi
    rw [hs.stageCurve_line] at h
    exact absurd h.symm (hlo a hai ha t s)
  · rw [hs.stageCurve_of_ne f τ hbi hbj] at h
    exact U.eq_imp a b s t h

/-- The framed link with the graph of `f` and the lowered circle of the share `τ`, the fields
turned upwards by `σ` and `τ`. -/
def stage {f : ℝ → ℝ} (hf : Profile f) (σ : ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : SpatialFramedLink where
  numComponents := U.numComponents
  curve := hs.stageCurve f τ
  smooth l := by
    rcases eq_or_ne l j with rfl | hj
    · rw [hs.stageCurve_circle]
      exact (hs.contDiff_circleCurve contDiff_const fun _ => hτ).1.comp
        ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
    rcases eq_or_ne l i with rfl | hi
    · rw [hs.stageCurve_line]
      exact (hs.contDiff_lineCurve (F := fun _ => f) (hf.contDiff.comp contDiff_snd)
        fun _ => hf).comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
    · rw [hs.stageCurve_of_ne f τ hi hj]
      exact U.smooth l
  periodic l t := by
    rcases eq_or_ne l j with rfl | hj
    · simp [hs.stageCurve_circle, circleCurve, circlePoint, mul_add, cos_add_two_pi,
        sin_add_two_pi]
    rcases eq_or_ne l i with rfl | hi
    · rw [hs.stageCurve_line, lineCurve, lineCurve, windowX_periodic t, U.periodic l t]
    · rw [hs.stageCurve_of_ne f τ hi hj]
      exact U.periodic l t
  deriv_ne_zero l t := by
    rcases eq_or_ne l j with rfl | hj
    · rw [hs.stageCurve_circle, (hs.hasDerivAt_circleCurve hτ t).deriv]
      refine (map_ne_zero_iff _ (hs.chart.fderiv_injective _ (hs.circlePoint_mem hτ t))).2 ?_
      intro e
      simp only [Prod.mk_eq_zero, and_true] at e
      have h1 : (1 + τ) ≠ 0 := by linarith [hτ.1]
      simp only [mul_eq_zero, h1, false_or, neg_eq_zero, two_pi_pos.ne', or_false] at e
      nlinarith [sin_sq_add_cos_sq (2 * π * t), e.1, e.2]
    rcases eq_or_ne l i with rfl | hi
    · rw [hs.stageCurve_line]
      rcases lt_or_ge |windowX t| 5 with h | h
      · rw [(hs.hasDerivAt_lineCurve hf h).deriv]
        refine (map_ne_zero_iff _ (hs.chart.fderiv_injective _ (hs.mem_box_graph hf h))).2 ?_
        simp [pi_ne_zero]
      · rw [EventuallyEq.deriv_eq (f₁ := lineCurve q (U.curve l) f) (f := U.curve l)
          ((eventually_lt_abs_windowX (show (24 / 5 : ℝ) < |windowX t| by linarith)).mono
            fun y hy => hs.lineCurve_eq hf hy)]
        exact U.deriv_ne_zero l t
    · rw [hs.stageCurve_of_ne f τ hi hj]
      exact U.deriv_ne_zero l t
  eq_imp := hs.stageCurve_eq_imp hf hτ
  framing := hs.stageField f σ τ
  isFraming l := by
    rcases eq_or_ne l j with rfl | hj
    · rw [hs.stageCurve_circle, hs.stageField_circle]
      exact hs.isFraming_circle hτ
    rcases eq_or_ne l i with rfl | hi
    · rw [hs.stageCurve_line, hs.stageField_line]
      exact hs.isFraming_line hf σ
    · rw [hs.stageCurve_of_ne f τ hi hj, hs.stageField_of_ne f σ τ hi hj]
      exact U.isFraming l

/-- The stage of the line without turning is the link. -/
theorem isIsotopicVia_stage_line (hf : Profile fun _ => -3) (h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1) :
    U.IsIsotopicVia (hs.stage hf 0 h0) (Equiv.refl _) := by
  have hc : hs.stageCurve (fun _ => -3) 0 = U.curve := funext fun l => by
    rcases eq_or_ne l j with rfl | hj
    · rw [hs.stageCurve_circle, hs.circleCurve_zero.1]
    rcases eq_or_ne l i with rfl | hi
    · rw [hs.stageCurve_line, hs.lineCurve_line.1]
    · rw [hs.stageCurve_of_ne _ _ hi hj]
  have hv : hs.stageField (fun _ => -3) 0 0 = U.framing := funext fun l => by
    rcases eq_or_ne l j with rfl | hj
    · rw [hs.stageField_circle, hs.circleCurve_zero.2]
    rcases eq_or_ne l i with rfl | hi
    · rw [hs.stageField_line, hs.lineCurve_line.2]
    · rw [hs.stageField_of_ne _ _ _ hi hj]
  refine SpatialFramedLink.isIsotopicVia_of_family (F := U) (G := hs.stage hf 0 h0)
    (Equiv.refl _) (H := fun l _ => U.curve l)
    (W := fun l _ => U.framing l) (fun l => (U.smooth l).comp contDiff_snd)
    (fun l => (U.isFraming l).smooth.comp contDiff_snd) (fun l _ => U.periodic l)
    (fun l _ => U.deriv_ne_zero l) (fun _ => U.eq_imp) (fun l _ => U.isFraming l) (fun _ => rfl)
    (fun _ => rfl) (fun l => (congrFun hc l).symm) fun l => (congrFun hv l).symm

/-- Stages along a smooth path of data are isotopic. -/
theorem isIsotopicVia_stage {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (uncurry F))
    (hP : ∀ u, Profile (F u)) {σ τ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hτ : ContDiff ℝ ∞ τ) (hτI : ∀ u, τ u ∈ Icc (0 : ℝ) 1)
    {f f' : ℝ → ℝ} (hf : Profile f) (hf' : Profile f') {a a' b b' : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1)
    (hF0 : F 0 = f) (hF1 : F 1 = f') (hσ0 : σ 0 = a) (hσ1 : σ 1 = a') (hτ0 : τ 0 = b)
    (hτ1 : τ 1 = b') :
    (hs.stage hf a hb).IsIsotopicVia (hs.stage hf' a' hb') (Equiv.refl _) := by
  let S : ℝ → SpatialFramedLink := fun u => hs.stage (hP u) (σ u) (hτI u)
  refine SpatialFramedLink.isIsotopicVia_of_family (F := hs.stage hf a hb)
    (G := hs.stage hf' a' hb') (Equiv.refl _)
    (H := fun l u => hs.stageCurve (F u) (τ u) l)
    (W := fun l u => hs.stageField (F u) (σ u) (τ u) l)
    (fun l => ?_) (fun l => ?_) (fun l u => (S u).periodic l) (fun l u => (S u).deriv_ne_zero l)
    (fun u => (S u).eq_imp) (fun l u => (S u).isFraming l) (fun l => ?_) (fun l => ?_) (fun l => ?_)
    fun l => ?_
  · change Fin U.numComponents at l
    rcases eq_or_ne l j with rfl | hj
    · simpa only [hs.stageCurve_circle] using (hs.contDiff_circleCurve hτ hτI).1
    rcases eq_or_ne l i with rfl | hi
    · simpa only [hs.stageCurve_line] using hs.contDiff_lineCurve hF hP
    · simp only [hs.stageCurve_of_ne _ _ hi hj]
      exact (U.smooth l).comp contDiff_snd
  · change Fin U.numComponents at l
    rcases eq_or_ne l j with rfl | hj
    · simpa only [hs.stageField_circle] using (hs.contDiff_circleCurve hτ hτI).2
    rcases eq_or_ne l i with rfl | hi
    · simpa only [hs.stageField_line] using hs.contDiff_lineField hF hP hσ
    · simp only [hs.stageField_of_ne _ _ _ hi hj]
      exact (U.isFraming l).smooth.comp contDiff_snd
  · show hs.stageCurve (F 0) (τ 0) l = hs.stageCurve f b l
    rw [hF0, hτ0]
  · show hs.stageField (F 0) (σ 0) (τ 0) l = hs.stageField f a b l
    rw [hF0, hσ0, hτ0]
  · show hs.stageCurve (F 1) (τ 1) l = hs.stageCurve f' b' l
    rw [hF1, hτ1]
  · show hs.stageField (F 1) (σ 1) (τ 1) l = hs.stageField f' a' b' l
    rw [hF1, hσ1, hτ1]

end IsSite

end HandleCalculus.Detour

end
