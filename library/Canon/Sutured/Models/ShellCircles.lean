/-
Circles in the punctured plane that are graphs over the unit circle.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Graph circles in the punctured plane

In the coordinates `u = log |w|` and `x = Re w / |w|` of the punctured plane the circle
`Sutured.Shell.graphCircle a b` is `u = a x + b`.  Two such circles with opposite parameters are
the circles of the model diagrams on the shell: for `(0, 1)` they are parallel and bound an
annulus, for `(1, 0)` they cross at `± i` and bound two bigons.

## Main results

* `Sutured.Shell.range_graphCircle`: the circle as a set.
* `Sutured.Shell.isAdmissibleDiagram_crossed`: the crossing pair is admissible relative to the
  two unbounded regions.
* `Sutured.Shell.not_isAdmissibleDiagram_parallel`: a parallel pair is not admissible relative
  to any points outside the annulus between them.
-/

open scoped Manifold ContDiff Topology
open Set Complex

noncomputable section

namespace Sutured.Shell

attribute [local instance] finrank_real_complex_fact'

/-- The plane less the origin. -/
def puncturedPlane : Set ℂ := {w | w ≠ 0}

/-- The logarithm of the distance from the origin. -/
def logRadius (w : ℂ) : ℝ := Real.log ‖w‖

/-- The cosine of the argument. -/
def cosArg (w : ℂ) : ℝ := w.re / ‖w‖

/-- The circle `u = a x + b`. -/
def graphCircle (a b : ℝ) (z : Circle) : ℂ := (Real.exp (a * (z : ℂ).re + b) : ℂ) * z

theorem norm_graphCircle (a b : ℝ) (z : Circle) :
    ‖graphCircle a b z‖ = Real.exp (a * (z : ℂ).re + b) := by
  rw [graphCircle, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg
    (Real.exp_pos _).le]

theorem graphCircle_ne_zero (a b : ℝ) (z : Circle) : graphCircle a b z ≠ 0 :=
  norm_pos_iff.1 ((norm_graphCircle a b z).symm ▸ Real.exp_pos _)

theorem cosArg_graphCircle (a b : ℝ) (z : Circle) :
    cosArg (graphCircle a b z) = (z : ℂ).re := by
  rw [cosArg, norm_graphCircle]
  simp only [graphCircle, Complex.re_ofReal_mul]
  exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'

theorem logRadius_graphCircle (a b : ℝ) (z : Circle) :
    logRadius (graphCircle a b z) = a * (z : ℂ).re + b := by
  rw [logRadius, norm_graphCircle, Real.log_exp]

theorem range_graphCircle (a b : ℝ) :
    range (graphCircle a b) = {w | w ≠ 0 ∧ logRadius w = a * cosArg w + b} := by
  ext w
  refine ⟨?_, fun ⟨hw, h⟩ => ?_⟩
  · rintro ⟨z, rfl⟩
    exact ⟨graphCircle_ne_zero a b z, by rw [logRadius_graphCircle, cosArg_graphCircle]⟩
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hz : w / (‖w‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
      simp [Submonoid.unitSphere, hn.ne']
    refine ⟨⟨w / (‖w‖ : ℂ), hz⟩, ?_⟩
    show (Real.exp (a * (w / (‖w‖ : ℂ)).re + b) : ℂ) * (w / (‖w‖ : ℂ)) = w
    rw [show (w / (‖w‖ : ℂ)).re = cosArg w by simp [cosArg, Complex.div_ofReal_re], ← h,
      logRadius, Real.exp_log hn, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]

theorem contMDiff_graphCircle (a b : ℝ) : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle a b) := by
  have h : ContDiff ℝ ∞ fun z : ℂ => (Real.exp (a * z.re + b) : ℂ) * z :=
    (Complex.ofRealCLM.contDiff.comp
      (((contDiff_const.mul Complex.reCLM.contDiff).add contDiff_const).exp)).mul contDiff_id
  exact h.contMDiff.comp contMDiff_coe_sphere

theorem injective_graphCircle (a b : ℝ) : Function.Injective (graphCircle a b) := by
  intro z z' h
  have hx : (z : ℂ).re = (z' : ℂ).re := by
    rw [← cosArg_graphCircle a b z, h, cosArg_graphCircle]
  refine Circle.ext ?_
  have h' : (Real.exp (a * (z : ℂ).re + b) : ℂ) * z = Real.exp (a * (z : ℂ).re + b) * z' := by
    simpa only [graphCircle, hx] using h
  exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') h'

/-- The velocity of a graph circle: the point times `i` less `a` times the sine of the argument. -/
theorem hasDerivAt_graphCircle (a b : ℝ) (z : Circle) :
    HasDerivAt (fun θ : ℝ => graphCircle a b (z * Circle.exp θ))
      (graphCircle a b z * (((-(a * (z : ℂ).im) : ℝ) : ℂ) + I)) 0 := by
  have he : HasDerivAt (fun θ : ℝ => ((z * Circle.exp θ : Circle) : ℂ)) ((z : ℂ) * I) 0 := by
    have h : HasDerivAt (fun θ : ℝ => (z : ℂ) * Complex.exp (θ * I)) ((z : ℂ) * I) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const I).cexp).const_mul (z : ℂ)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => by simp [Circle.coe_exp])
  have hre : HasDerivAt (fun θ : ℝ => ((z * Circle.exp θ : Circle) : ℂ).re) (-(z : ℂ).im) 0 := by
    simpa [Complex.mul_I_re, Function.comp_def] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) he
  refine ((((hre.const_mul a).add_const b).exp.ofReal_comp).mul he).congr_deriv ?_
  simp [graphCircle]
  ring

theorem cosArg_smul {r : ℝ} (hr : 0 < r) (w : ℂ) : cosArg ((r : ℂ) * w) = cosArg w := by
  rw [cosArg, cosArg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Complex.re_ofReal_mul, mul_div_mul_left _ _ hr.ne']

theorem logRadius_smul {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) :
    logRadius ((r : ℂ) * w) = Real.log r + logRadius w := by
  rw [logRadius, logRadius, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Real.log_mul hr.ne' (norm_ne_zero_iff.2 hw)]

theorem continuousOn_logRadius : ContinuousOn logRadius puncturedPlane :=
  continuous_norm.continuousOn.log fun _ hw => norm_ne_zero_iff.2 hw

theorem continuousOn_cosArg : ContinuousOn cosArg puncturedPlane :=
  Complex.continuous_re.continuousOn.div continuous_norm.continuousOn fun _ hw =>
    norm_ne_zero_iff.2 hw

theorem abs_cosArg_le (w : ℂ) : |cosArg w| ≤ 1 := by
  rw [cosArg, abs_div, abs_norm]
  exact div_le_one_of_le₀ (Complex.abs_re_le_norm w) (norm_nonneg w)

/-- Parallel circles: the annulus between them is a non-negative periodic domain. -/
theorem not_isAdmissibleDiagram_parallel {b : ℝ} (hb : 0 < b) {B : Set ℂ}
    (hB : ∀ w ∈ B, ¬|logRadius w| < b) :
    ¬ Manifold3.IsAdmissibleDiagram puncturedPlane (fun _ : Fin 1 => graphCircle 0 b)
      (fun _ : Fin 1 => graphCircle 0 (-b)) B := by
  have hA : ∀ c : ℝ, Manifold3.circleSet (fun _ : Fin 1 => graphCircle 0 c) =
      {w | w ≠ 0 ∧ logRadius w = c} := fun c => by
    ext w
    simp [Manifold3.circleSet, range_graphCircle]
  have hcst : ∀ x ∈ puncturedPlane \ (Manifold3.circleSet (fun _ : Fin 1 => graphCircle 0 b) ∪
      Manifold3.circleSet (fun _ : Fin 1 => graphCircle 0 (-b))),
      ∀ y ∈ connectedComponentIn (puncturedPlane \
        (Manifold3.circleSet (fun _ : Fin 1 => graphCircle 0 b) ∪
          Manifold3.circleSet (fun _ : Fin 1 => graphCircle 0 (-b)))) x,
        (|logRadius y| < b ↔ |logRadius x| < b) := by
    intro x hx y hy
    set C := connectedComponentIn (puncturedPlane \
      (Manifold3.circleSet (fun _ : Fin 1 => graphCircle 0 b) ∪
        Manifold3.circleSet (fun _ : Fin 1 => graphCircle 0 (-b)))) x
    have hsub : C ⊆ puncturedPlane \ _ := connectedComponentIn_subset _ _
    have hI : IsPreconnected ((fun w => |logRadius w|) '' C) :=
      isPreconnected_connectedComponentIn.image _
        ((continuous_abs.comp_continuousOn continuousOn_logRadius).mono
          fun w hw => (hsub hw).1)
    have hne : ∀ w ∈ C, |logRadius w| ≠ b := fun w hw h => by
      have := (hsub hw).2
      simp only [hA, mem_union, mem_ofPred_eq, not_or] at this
      rcases (abs_eq hb.le).1 h with h | h
      exacts [this.1 ⟨(hsub hw).1, h⟩, this.2 ⟨(hsub hw).1, h⟩]
    have hxC : x ∈ C := mem_connectedComponentIn hx
    have key : ∀ p ∈ C, ∀ q ∈ C, |logRadius p| < b → |logRadius q| < b := fun p hp q hq h => by
      by_contra hn
      obtain ⟨w, hw, hwb⟩ := hI.Icc_subset (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
        ⟨h.le, not_lt.1 hn⟩
      exact hne w hw hwb
    exact ⟨key y hy x hxC, key x hxC y hy⟩
  intro h
  classical
  have := h (fun w => if |logRadius w| < b then 1 else 0) ⟨fun x hx y hy => by
      exact if_congr (hcst x hx y hy) rfl rfl, fun y hy => by simp [hB y hy], fun p hp => ?_⟩
    (fun y _ => by split_ifs <;> norm_num) 1 ⟨one_ne_zero, ?_⟩
  · simp [logRadius, hb] at this
  · simp only [hA] at hp
    linarith [hp.1.2, hp.2.2]
  · simp [hA, logRadius, hb.ne, hb.ne']

/-- The region `|u| < σ x` between the crossed circles. -/
def bigon (σ : ℝ) : Set ℂ := {w | w ≠ 0 ∧ |logRadius w| < σ * cosArg w}

theorem isPreconnected_bigon_one : IsPreconnected (bigon 1) := by
  have h : bigon 1 = Complex.exp ''
      {ζ : ℂ | |ζ.re| < Real.cos ζ.im ∧ |ζ.im| < Real.pi / 2} := by
    ext w
    constructor
    · rintro ⟨hw, h⟩
      refine ⟨Complex.log w, ⟨?_, ?_⟩, Complex.exp_log hw⟩
      · rw [Complex.log_re, Complex.log_im, Complex.cos_arg hw]
        simpa [logRadius, cosArg] using h
      · rw [Complex.log_im, Complex.abs_arg_lt_pi_div_two_iff]
        refine Or.inl ?_
        have : 0 < cosArg w := lt_of_le_of_lt (abs_nonneg _) (by simpa using h)
        exact (div_pos_iff_of_pos_right (norm_pos_iff.2 hw)).1 this
    · rintro ⟨ζ, ⟨h1, -⟩, rfl⟩
      refine ⟨Complex.exp_ne_zero ζ, ?_⟩
      rw [one_mul, logRadius, cosArg, Complex.norm_exp, Real.log_exp, Complex.exp_re,
        mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
      exact h1
  rw [h]
  refine IsPreconnected.image ?_ _ Complex.continuous_exp.continuousOn
  suffices hs : StarConvex ℝ (0 : ℂ) {ζ : ℂ | |ζ.re| < Real.cos ζ.im ∧ |ζ.im| < Real.pi / 2} from
    (hs.isPathConnected ⟨by simp, by simp [Real.pi_pos]⟩).isConnected.isPreconnected
  rintro ζ ⟨h1, h2⟩ s t hs ht hst
  have ht1 : t ≤ 1 := by linarith
  have habs : |t * ζ.im| ≤ |ζ.im| := by
    rw [abs_mul, abs_of_nonneg ht]; exact mul_le_of_le_one_left (abs_nonneg _) ht1
  refine ⟨?_, ?_⟩
  · calc |(s • (0 : ℂ) + t • ζ).re| = t * |ζ.re| := by simp [abs_mul, abs_of_nonneg ht]
      _ ≤ |ζ.re| := mul_le_of_le_one_left (abs_nonneg _) ht1
      _ < Real.cos ζ.im := h1
      _ ≤ Real.cos (s • (0 : ℂ) + t • ζ).im := by
          rw [← Real.cos_abs ζ.im, ← Real.cos_abs (s • (0 : ℂ) + t • ζ).im]
          refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ (by simpa using habs)
          linarith [Real.pi_pos]
  · simp only [Complex.add_im, Complex.smul_im, Complex.zero_im, smul_eq_mul, mul_zero, zero_add]
    linarith

theorem isPreconnected_bigon_neg_one : IsPreconnected (bigon (-1)) := by
  have h : bigon (-1) = (fun w : ℂ => -w) '' bigon 1 := by
    ext w
    simp [bigon, logRadius, cosArg, neg_div]
  rw [h]
  exact isPreconnected_bigon_one.image _ continuous_neg.continuousOn

/-- The coordinates `(u + x, u - x)` as a complex number. -/
def crossCoord (w : ℂ) : ℂ := ⟨logRadius w + cosArg w, logRadius w - cosArg w⟩

/-- The inverse of `crossCoord` on the upper half plane. -/
def crossInv (z : ℂ) : ℂ :=
  (Real.exp ((z.re + z.im) / 2) : ℂ) * ⟨(z.re - z.im) / 2, Real.sqrt (1 - ((z.re - z.im) / 2) ^ 2)⟩

theorem abs_re_sub_im_lt {z : ℂ} (hz : ‖z‖ < 1) : |(z.re - z.im) / 2| < 1 := by
  have h1 := (Complex.abs_re_le_norm z).trans_lt hz
  have h2 := (Complex.abs_im_le_norm z).trans_lt hz
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith

theorem crossInv_spec {z : ℂ} (hz : ‖z‖ < 1) :
    crossInv z ≠ 0 ∧ 0 < (crossInv z).im ∧ crossCoord (crossInv z) = z := by
  set x := (z.re - z.im) / 2
  have hx : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (abs_re_sub_im_lt hz)
  have hy : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hn : ‖crossInv z‖ = Real.exp ((z.re + z.im) / 2) := by
    rw [crossInv, norm_mul, Complex.norm_real, Complex.norm_eq_sqrt_sq_add_sq,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    simp only
    rw [Real.sq_sqrt (by simp only [x] at hx; linarith), add_sub_cancel, Real.sqrt_one, mul_one]
  have hre : (crossInv z).re = Real.exp ((z.re + z.im) / 2) * x := by
    rw [crossInv, Complex.re_ofReal_mul]
  refine ⟨norm_pos_iff.1 (hn.symm ▸ Real.exp_pos _), ?_, ?_⟩
  · rw [crossInv, Complex.im_ofReal_mul]
    exact mul_pos (Real.exp_pos _) hy
  · have hc : cosArg (crossInv z) = x := by
      rw [cosArg, hn, hre, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    have hl : logRadius (crossInv z) = (z.re + z.im) / 2 := by rw [logRadius, hn, Real.log_exp]
    apply Complex.ext <;> simp [crossCoord, hc, hl, x] <;> ring

theorem crossInv_crossCoord {w : ℂ} (hw : w ≠ 0) (him : 0 < w.im) :
    crossInv (crossCoord w) = w := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have he : crossInv (crossCoord w) =
      (‖w‖ : ℂ) * ⟨cosArg w, Real.sqrt (1 - cosArg w ^ 2)⟩ := by
    simp only [crossInv, crossCoord]
    rw [show (logRadius w + cosArg w + (logRadius w - cosArg w)) / 2 = logRadius w by ring,
      show (logRadius w + cosArg w - (logRadius w - cosArg w)) / 2 = cosArg w by ring,
      logRadius, Real.exp_log hn]
  have hs : Real.sqrt (1 - cosArg w ^ 2) = w.im / ‖w‖ := by
    rw [show 1 - cosArg w ^ 2 = (w.im / ‖w‖) ^ 2 by
      rw [cosArg, div_pow, div_pow, eq_comm, eq_sub_iff_add_eq, ← add_div,
        div_eq_one_iff_eq (pow_pos hn 2).ne', ← Complex.sq_norm_sub_sq_re]
      ring, Real.sqrt_sq (div_pos him hn).le]
  rw [he, hs]
  apply Complex.ext
  · simp [cosArg]; field_simp
  · simp; field_simp

/-- The crossing chart of the crossed circles at `i`. -/
def crossChart : OpenPartialHomeomorph puncturedPlane ℂ where
  toFun w := crossCoord w
  invFun z := if hz : ‖z‖ < 1 then ⟨crossInv z, (crossInv_spec hz).1⟩ else ⟨1, one_ne_zero⟩
  source := {w | 0 < (w : ℂ).im ∧ ‖crossCoord w‖ < 1}
  target := Metric.ball 0 1
  map_source' w hw := mem_ball_zero_iff.2 hw.2
  map_target' z hz := by
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    obtain ⟨-, h2, h3⟩ := crossInv_spec hz'
    simpa [hz', h3] using h2
  left_inv' w hw := by
    rw [dif_pos hw.2]
    exact Subtype.ext (crossInv_crossCoord w.2 hw.1)
  right_inv' z hz := by
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    rw [dif_pos hz']
    exact (crossInv_spec hz').2.2
  open_source := by
    have hc : Continuous fun w : puncturedPlane => crossCoord (w : ℂ) := by
      refine (Complex.equivRealProdCLM.symm.continuous.comp
        (((continuousOn_logRadius.domRestrict).add continuousOn_cosArg.domRestrict).prodMk
          ((continuousOn_logRadius.domRestrict).sub continuousOn_cosArg.domRestrict))).congr
        fun w => ?_
      apply Complex.ext <;> simp [crossCoord]
    exact (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val)).inter
      (isOpen_lt hc.norm continuous_const)
  open_target := Metric.isOpen_ball
  continuousOn_toFun := by
    refine Continuous.continuousOn ?_
    refine (Complex.equivRealProdCLM.symm.continuous.comp
      (((continuousOn_logRadius.domRestrict).add continuousOn_cosArg.domRestrict).prodMk
        ((continuousOn_logRadius.domRestrict).sub continuousOn_cosArg.domRestrict))).congr
      fun w => ?_
    apply Complex.ext <;> simp [crossCoord]
  continuousOn_invFun := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have hc : Continuous crossInv := by
      refine ((Complex.continuous_ofReal.comp ((Complex.continuous_re.add
        Complex.continuous_im).div_const 2).rexp)).mul ?_
      refine (Complex.equivRealProdCLM.symm.continuous.comp
        (((Complex.continuous_re.sub Complex.continuous_im).div_const 2).prodMk
          (((continuous_const (y := (1 : ℝ))).sub
            (((Complex.continuous_re.sub Complex.continuous_im).div_const 2).pow 2)).sqrt))).congr
        fun z => ?_
      apply Complex.ext <;> simp
    refine hc.continuousOn.congr fun z hz => ?_
    simp [mem_ball_zero_iff.1 hz]

theorem circleSet_crossed :
    Manifold3.circleSet (fun _ : Fin 1 => graphCircle 1 0) ∪
        Manifold3.circleSet (fun _ : Fin 1 => graphCircle (-1) 0) =
      {w | w ≠ 0 ∧ |logRadius w| = |cosArg w|} := by
  ext w
  simp [Manifold3.circleSet, range_graphCircle, abs_eq_abs, and_or_left]

/-- The crossed circles are admissible relative to the two regions `|x| < |u|`. -/
theorem isAdmissibleDiagram_crossed {B : Set ℂ}
    (hB : ∀ w : ℂ, w ≠ 0 → |cosArg w| < |logRadius w| → w ∈ B) :
    Manifold3.IsAdmissibleDiagram puncturedPlane (fun _ : Fin 1 => graphCircle 1 0)
      (fun _ : Fin 1 => graphCircle (-1) 0) B := by
  intro φ hφ h0
  set A := Manifold3.circleSet (fun _ : Fin 1 => graphCircle 1 0)
  set A' := Manifold3.circleSet (fun _ : Fin 1 => graphCircle (-1) 0)
  have hcompl : ∀ {w : ℂ}, w ≠ 0 → |logRadius w| ≠ |cosArg w| →
      w ∈ puncturedPlane \ (A ∪ A') := fun {w} hw h =>
    ⟨hw, by rw [circleSet_crossed]; exact fun h' => h h'.2⟩
  have hsub : ∀ σ : ℝ, σ ^ 2 = 1 → bigon σ ⊆ puncturedPlane \ (A ∪ A') := by
    intro σ hσ w ⟨hw, h⟩
    refine hcompl hw (ne_of_lt ?_)
    rcases sq_eq_one_iff.1 hσ with rfl | rfl
    · exact h.trans_le (by simpa using le_abs_self _)
    · exact h.trans_le (by simpa using neg_le_abs _)
  have hp : crossCoord I = 0 := by
    apply Complex.ext <;> simp [crossCoord, logRadius, cosArg]
  have hsymm : crossInv 0 = I := by
    rw [← hp, crossInv_crossCoord Complex.I_ne_zero (by simp)]
  have hc : Manifold3.IsCrossingChart puncturedPlane A A' I crossChart := by
    have hv : ∀ z : ℂ, ‖z‖ < 1 → ((crossChart.symm z : puncturedPlane) : ℂ) = crossInv z :=
      fun z hz => by
        show ((if hz : ‖z‖ < 1 then (⟨crossInv z, (crossInv_spec hz).1⟩ : puncturedPlane)
          else ⟨1, one_ne_zero⟩ : puncturedPlane) : ℂ) = _
        rw [dif_pos hz]
    refine ⟨rfl, by rw [hv 0 (by simp)]; exact hsymm, fun z hz => ?_⟩
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    obtain ⟨h1, -, h3⟩ := crossInv_spec hz'
    rw [hv z hz']
    have hre : z.re = logRadius (crossInv z) + cosArg (crossInv z) := by
      conv_lhs => rw [← h3]
      rfl
    have him : z.im = logRadius (crossInv z) - cosArg (crossInv z) := by
      conv_lhs => rw [← h3]
      rfl
    simp only [A, A', Manifold3.circleSet, iUnion_const, range_graphCircle, mem_ofPred_eq, one_mul,
      neg_one_mul, add_zero, him, hre, sub_eq_zero, add_eq_zero_iff_eq_neg, and_iff_right h1]
    exact ⟨trivial, trivial⟩
  have hI : I ∈ A ∩ A' := by
    simp [A, A', Manifold3.circleSet, range_graphCircle, logRadius, cosArg]
  let pts : ZMod 4 → ℂ := fun j => crossInv ((⟨1 / 4, 1 / 4⟩ : ℂ) * I ^ j.val)
  have hnorm : ∀ j : ZMod 4, ‖(⟨1 / 4, 1 / 4⟩ : ℂ) * I ^ j.val‖ < 1 := fun j => by
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_eq_sqrt_sq_add_sq,
      Real.sqrt_lt' one_pos]
    norm_num
  have hpts : ∀ j, pts j ∈ HeegaardFloer.cornerSet crossChart j := fun j => by
    refine ⟨_, ⟨hnorm j, ?_, ?_⟩, ?_⟩
    rotate_left 2
    · show ((if hz : _ then (⟨crossInv _, (crossInv_spec hz).1⟩ : puncturedPlane)
        else ⟨1, one_ne_zero⟩ : puncturedPlane) : ℂ) = _
      rw [dif_pos (hnorm j)]
    all_goals
      rw [mul_assoc, ← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow, mul_one]
      norm_num
  have hsum := hφ.2.2 I hI crossChart hc pts hpts
  have hval : ∀ j, logRadius (pts j) + cosArg (pts j) = ((⟨1 / 4, 1 / 4⟩ : ℂ) * I ^ j.val).re ∧
      logRadius (pts j) - cosArg (pts j) = ((⟨1 / 4, 1 / 4⟩ : ℂ) * I ^ j.val).im := fun j => by
    have h := (crossInv_spec (hnorm j)).2.2
    exact ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  have hne : ∀ j, pts j ≠ 0 := fun j => (crossInv_spec (hnorm j)).1
  have e0 : φ (pts 0) = 0 := by
    refine hφ.2.1 _ (hB _ (hne 0) ?_)
    have := hval 0
    rw [show (0 : ZMod 4).val = 0 from rfl] at this
    simp at this
    rw [show cosArg (pts 0) = 0 by linarith, show logRadius (pts 0) = 1 / 4 by linarith]
    norm_num
  have e2 : φ (pts 2) = 0 := by
    refine hφ.2.1 _ (hB _ (hne 2) ?_)
    have := hval 2
    simp [show (2 : ZMod 4).val = 2 from rfl, pow_two] at this
    rw [show cosArg (pts 2) = 0 by linarith, show logRadius (pts 2) = -(1 / 4) by linarith]
    norm_num
  have hb1 : pts 1 ∈ bigon (-1) := by
    have := hval 1
    simp [show (1 : ZMod 4).val = 1 from rfl] at this
    refine ⟨hne 1, ?_⟩
    rw [show cosArg (pts 1) = -(1 / 4) by linarith, show logRadius (pts 1) = 0 by linarith]
    norm_num
  have hb3 : pts 3 ∈ bigon 1 := by
    have := hval 3
    simp [show (3 : ZMod 4).val = 3 from rfl, pow_succ, Complex.mul_re, Complex.mul_im] at this
    refine ⟨hne 3, ?_⟩
    rw [show cosArg (pts 3) = 1 / 4 by linarith, show logRadius (pts 3) = 0 by linarith]
    norm_num
  have h13 : φ (pts 1) + φ (pts 3) = 0 := by
    have hexp : ∀ f : ZMod 4 → ℤ,
        ∑ j : ZMod 4, (-1 : ℤ) ^ j.val * f j = f 0 - f 1 + f 2 - f 3 := fun f => by
      rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from by decide]
      simp [show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
        show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl,
        show (0 : ZMod 4) ≠ 1 from by decide, show (0 : ZMod 4) ≠ 2 from by decide,
        show (0 : ZMod 4) ≠ 3 from by decide, show (1 : ZMod 4) ≠ 2 from by decide,
        show (1 : ZMod 4) ≠ 3 from by decide, show (2 : ZMod 4) ≠ 3 from by decide]
      ring
    rw [hexp] at hsum
    linarith
  have hn1 := h0 _ (hsub (-1) (by norm_num) hb1)
  have hn3 := h0 _ (hsub 1 (by norm_num) hb3)
  rintro y ⟨hy, hyA⟩
  rw [circleSet_crossed] at hyA
  rcases lt_or_gt_of_ne (fun h => hyA ⟨hy, h⟩ : |logRadius y| ≠ |cosArg y|) with h | h
  · rcases le_total 0 (cosArg y) with hx | hx
    · have hyb : y ∈ bigon 1 := ⟨hy, by rwa [one_mul, ← abs_of_nonneg hx]⟩
      rw [hφ.1 (pts 3) (hsub 1 (by norm_num) hb3) y
        (isPreconnected_bigon_one.subset_connectedComponentIn hb3 (hsub 1 (by norm_num)) hyb)]
      linarith
    · have hyb : y ∈ bigon (-1) := ⟨hy, by rwa [neg_one_mul, ← abs_of_nonpos hx]⟩
      rw [hφ.1 (pts 1) (hsub (-1) (by norm_num) hb1) y
        (isPreconnected_bigon_neg_one.subset_connectedComponentIn hb1 (hsub (-1) (by norm_num))
          hyb)]
      linarith
  · exact hφ.2.1 y (hB y hy h)

end Sutured.Shell
