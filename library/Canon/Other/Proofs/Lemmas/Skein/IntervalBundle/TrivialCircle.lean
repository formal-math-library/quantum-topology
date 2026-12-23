import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.PlaneBridge
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ShrinkingLoop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Trivial circles in the zero section

A component of a link in an interval bundle that is a curve of the zero section bounding a disc
there is a trivial circle: when the other components lie in the section too, the link has the
class of the rest times `-A² - A⁻²`, up to a power of `-A³` for the framing. The component is
raised as a bridge knot, carried across the disc into a chart, and untwisted there.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

/-- A curve stops where it stops in a chart of the surface read in the plane. -/
lemma deriv_chart_eq_zero_iff (pl : E ≃L[ℝ] ℂ) {x : F} {γ : ℝ → F} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) (hx : γ t ∈ (chartAt H x).source) :
    deriv (fun u => pl (extChartAt I x (γ u))) t = 0 ↔ curveVelocity I γ t = 0 := by
  have hφ : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x) (γ t) := mdifferentiableAt_extChartAt hx
  have hcomp := mfderiv_comp t hφ hγ
  have hd : DifferentiableAt ℝ (fun u => extChartAt I x (γ u)) t :=
    mdifferentiableAt_iff_differentiableAt.1 (hφ.comp t hγ)
  rw [mfderiv_eq_fderiv] at hcomp
  have h1 : deriv (fun u => extChartAt I x (γ u)) t =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x) (γ t) (curveVelocity I γ t) := by
    rw [← fderiv_apply_one_eq_deriv]
    exact congrArg (fun l => l (1 : ℝ)) hcomp
  have h2 : deriv (fun u => pl (extChartAt I x (γ u))) t =
      pl (deriv (fun u => extChartAt I x (γ u)) t) :=
    ((pl : E →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
  rw [h2, map_eq_zero_iff pl pl.injective, h1]
  exact map_eq_zero_iff _
    (injective_mfderiv_extChartAt (I := I) (by rwa [extChartAt_source]))

variable [T2Space F] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M] {p : M → F} {s : F → M} {U : Set F}
  {o : ManifoldOrientation J M} {A' : Type*} [CommRing A'] {A : A'ˣ} {L : FramedLink J M}
  {i : Fin L.numComponents} (hb : IsIntervalBundleWithZeroSection I J p s)
  (hF : finrank ℝ E = 2) (hE : finrank ℝ E' = 3)
  (hsec : ∀ j, j ≠ i → ∀ t, L.curve j t = s (p (L.curve j t)))

include hb hF hE hsec

omit [T2Space F] in
/-- A bridge knot over a convex part of a chart, above the components in the section, is a trivial
circle. -/
theorem IsReachable.mk_chartBridge (R : SideHeight I J p s U) (C : FibreChart I J p s) {W : Set F}
    (hWU : W ⊆ U) (hWC : W ⊆ C.dom)
    (hstd : ∀ m a, p m ∈ W → m ≠ s (p m) → |a| < 1 →
      R.map (m, a) = C.point (p m, Real.sign (C.height m) * (a / 2)))
    {x : F} {r : ℝ} (hr : 0 < r)
    (hT : Metric.ball (extChartAt I x x) r ∩ Set.range I ⊆
      (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' W)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hγp : Periodic γ 1)
    (hγx : ∀ t, γ t ∈ (extChartAt I x).source ∧
      extChartAt I x (γ t) ∈ Metric.ball (extChartAt I x x) r)
    (hbr : IsBridgeLoop I γ)
    (h : IsReachable o A' A L i fun t => C.point (γ t, σ * (bridgeHeight t / 2))) :
    IsFramingMultiple o A' A (SkeinModule.mk o A' A L)
      (-((A : A') ^ 2 + (↑A⁻¹ : A') ^ 2) • SkeinModule.mk o A' A (L.omitComponent i)) := by
  classical
  set φ := extChartAt I x with hφ
  obtain ⟨pl⟩ : Nonempty (E ≃L[ℝ] ℂ) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [hF, Complex.finrank_real_complex])⟩
  set T : Set E := Metric.ball (φ x) r ∩ Set.range I with hTdef
  -- points raised over the part
  have hσabs : |σ| = 1 := by rcases hσ with e | e <;> simp [e]
  have hσ4 : σ / 4 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ σ / 4 ≠ 0 ∧ Real.sign (σ / 4) = σ := by
    rcases hσ with e | e <;> subst e
    · exact ⟨by norm_num, by norm_num, Real.sign_of_pos (by norm_num)⟩
    · exact ⟨by norm_num, by norm_num, Real.sign_of_neg (by norm_num)⟩
  have hps : ∀ y, p (s y) = y := by obtain ⟨-, -, h, -⟩ := hb; exact h
  have hpt : ∀ y ∈ W, p (C.point (y, σ / 4)) = y ∧
      C.point (y, σ / 4) ≠ s (p (C.point (y, σ / 4))) := fun y hy => by
    have h1 := C.proj_point y (hWC hy) _ hσ4.1
    refine ⟨h1, fun e => hσ4.2.1 ?_⟩
    rw [← C.height_point y (hWC hy) _ hσ4.1, e, h1, C.height_section y (hWC hy)]
  have hmap : ∀ y ∈ W, ∀ a, |a| < 1 →
      R.map (C.point (y, σ / 4), a) = C.point (y, σ * (a / 2)) := fun y hy a ha => by
    rw [hstd _ a (by rw [(hpt y hy).1]; exact hy) (hpt y hy).2 ha, (hpt y hy).1,
      C.height_point y (hWC hy) _ hσ4.1, hσ4.2.2]
  have hη1 : ∀ t, |bridgeHeight t| < 1 := fun t =>
    abs_lt.2 ⟨by linarith [(bridgeHeight_mem t).1], (bridgeHeight_mem t).2⟩
  -- families in the plane
  set Tc : Set ℂ := pl '' T
  have hTc : ∀ z ∈ Tc, pl.symm z ∈ φ.target ∧ φ.symm (pl.symm z) ∈ W := by
    rintro _ ⟨e, he, rfl⟩
    rw [pl.symm_apply_apply]
    exact hT he
  have hlift : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V → ℂ},
      ContDiff ℝ ∞ G → (∀ q, G q ∈ Tc) →
        ContMDiff 𝓘(ℝ, V) I ∞ fun q => φ.symm (pl.symm (G q)) := fun {V} _ _ {G} hG hGT =>
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).comp_contMDiff
      (pl.symm.contDiff.comp hG).contMDiff fun q => (hTc _ (hGT q)).1
  have hback : ∀ z ∈ Tc, φ (φ.symm (pl.symm z)) = pl.symm z := fun z hz =>
    φ.right_inv (hTc z hz).1
  have hsrc : ∀ z ∈ Tc, φ.symm (pl.symm z) ∈ (chartAt H x).source := fun z hz => by
    rw [← extChartAt_source I]; exact φ.map_target (hTc z hz).1
  have hvel : ∀ {g : ℝ → ℂ}, ContDiff ℝ ∞ g → (∀ t, g t ∈ Tc) → ∀ t,
      (curveVelocity I (fun u => φ.symm (pl.symm (g u))) t = 0 ↔ deriv g t = 0) := by
    intro g hg hgT t
    rw [← deriv_chart_eq_zero_iff pl ((hlift hg hgT).mdifferentiableAt (by simp)) (hsrc _ (hgT t))]
    simp only [← hφ, fun u => hback _ (hgT u), pl.apply_symm_apply]
  let P : (ℝ → ℂ) → Prop := fun ℓ =>
    IsReachable o A' A L i fun t => C.point (φ.symm (pl.symm (ℓ t)), σ * (bridgeHeight t / 2))
  have hP : ∀ G : ℝ × ℝ → ℂ, ContDiff ℝ ∞ G → (∀ u, Periodic (fun t => G (u, t)) 1) →
      (∀ q, G q ∈ Tc) → (∀ u, IsPlaneBridge fun t => G (u, t)) →
      P (fun t => G (0, t)) → P fun t => G (1, t) := by
    intro G hG hGp hGT hGb h0
    have hW' : ∀ q, φ.symm (pl.symm (G q)) ∈ W := fun q => (hTc _ (hGT q)).2
    have heq : ∀ u t, R.map (C.point (φ.symm (pl.symm (G (u, t))), σ / 4), bridgeHeight t) =
        C.point (φ.symm (pl.symm (G (u, t))), σ * (bridgeHeight t / 2)) := fun u t =>
      hmap _ (hW' _) _ (hη1 t)
    have := IsReachable.bridge_family (o := o) (A := A) hb R hE hsec
      (Γ := fun q => φ.symm (pl.symm (G q))) (hlift hG hGT)
      (fun u t => congrArg (fun z => φ.symm (pl.symm z)) (hGp u t)) (fun q => hWU (hW' q))
      (m := fun q => C.point (φ.symm (pl.symm (G q)), σ / 4))
      (continuous_iff_continuousAt.2 fun q =>
        (C.contMDiffAt_point _ (hWC (hW' q)) _ hσ4.1).continuousAt.comp_of_eq
          ((hlift hG hGT).continuous.continuousAt.prodMk continuousAt_const) rfl)
      (fun u t => congrArg (fun z => C.point (φ.symm (pl.symm z), σ / 4)) (hGp u t))
      (fun q => hpt _ (hW' q)) (a := 0) (b := 1)
      (fun u _ => ⟨fun t ht e => (hGb u).1 t ht (pl.symm.injective
          (φ.symm.injOn (hTc _ (hGT _)).1 (hTc _ (hGT _)).1 e)),
        fun t ht e => (hGb u).2 t ht
          ((hvel (hG.comp (contDiff_const.prodMk contDiff_id)) (fun v => hGT _) t).1 e)⟩)
      (by simpa only [heq] using h0)
    simpa only [heq] using this
  -- the loop read in the plane
  set ℓ : ℝ → ℂ := fun t => pl (φ (γ t)) with hℓ
  have hℓT : ∀ t, ℓ t ∈ Tc := fun t => ⟨φ (γ t), ⟨(hγx t).2,
    extChartAt_target_subset_range x (φ.map_source (hγx t).1)⟩, rfl⟩
  have hℓγ : (fun t => φ.symm (pl.symm (ℓ t))) = γ := funext fun t => by
    simp only [hℓ, pl.symm_apply_apply]
    exact φ.left_inv (hγx t).1
  have hℓs : ContDiff ℝ ∞ ℓ := pl.contDiff.comp (contMDiff_iff_contDiff.1
    ((contMDiffOn_extChartAt (I := I) (n := ∞)).comp_contMDiff hγ fun t => by
      rw [← extChartAt_source I]; exact (hγx t).1))
  have hℓbr : IsPlaneBridge ℓ := ⟨fun t ht e => hbr.1 t ht
      (φ.injOn (hγx t).1 (hγx _).1 (pl.injective e)),
    fun t ht e => hbr.2 t ht (by
      have := (hvel hℓs hℓT t).2 e
      rwa [hℓγ] at this)⟩
  -- an interior disc
  obtain ⟨e, heI, her⟩ := Metric.mem_closure_iff.1
    (I.range_subset_closure_interior (extChartAt_target_subset_range x (mem_extChartAt_target x)))
    r hr
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1
    (pl.isOpenMap _ (Metric.isOpen_ball.inter (isOpen_interior (s := Set.range I)))) (pl e)
    (mem_image_of_mem pl (⟨by rwa [Metric.mem_ball, dist_comm], heI⟩ :
      e ∈ Metric.ball (φ x) r ∩ interior (Set.range I)))
  have hint : ∀ z ∈ Metric.ball (pl e) ρ₀, z ∈ Tc ∧ pl.symm z ∈ interior (Set.range I) := by
    intro z hz
    obtain ⟨e', he', rfl⟩ := hball hz
    exact ⟨⟨e', ⟨he'.1, interior_subset he'.2⟩, rfl⟩, by rw [pl.symm_apply_apply]; exact he'.2⟩
  set ε := min (1 / 8) (ρ₀ / 4)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε8 : ε ≤ 1 / 8 := min_le_left _ _
  have hε4 : ε ≤ ρ₀ / 4 := min_le_right _ _
  have hcircle := exists_circle_of_planeBridge (T := Tc)
    (((convex_ball _ _).inter I.convex_range).linear_image pl.toLinearMap) (e₀ := pl e) (ρ := ε / 2)
    (half_pos hε) (fun z hz => (hint z ((Metric.closedBall_subset_ball (by linarith)) hz)).1)
    hP hℓs (fun t => by simp only [hℓ, hγp t]) hℓT hℓbr
    (by show IsReachable o A' A L i _; simpa only [congrFun hℓγ] using h)
  -- the round circle as a curve of the surface
  set circ : ℝ → ℂ := fun t =>
    pl e + (ε / 2 / 4 : ℝ) • ((Real.cos (2 * π * t) : ℂ) + Real.sin (2 * π * t) * Complex.I)
  have hre : ∀ t, (circ t).re = (pl e).re + ε / 2 / 4 * Real.cos (2 * π * t) ∧
      (circ t).im = (pl e).im + ε / 2 / 4 * Real.sin (2 * π * t) := fun t => by
    simp only [circ, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, smul_eq_mul]
    constructor <;> ring
  have hcircB : ∀ t, circ t ∈ Metric.ball (pl e) ρ₀ := fun t => by
    have : ‖circ t - pl e‖ ≤ |(circ t - pl e).re| + |(circ t - pl e).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [Complex.sub_re, Complex.sub_im, (hre t).1, (hre t).2, add_sub_cancel_left, abs_mul,
      abs_of_pos (show 0 < ε / 2 / 4 by positivity)] at this
    nlinarith [Real.abs_cos_le_one (2 * π * t), Real.abs_sin_le_one (2 * π * t)]
  have hcircT : ∀ t, circ t ∈ Tc := fun t => (hint _ (hcircB t)).1
  have hcircs : ContDiff ℝ ∞ circ := by
    have h2 : ContDiff ℝ ∞ fun t : ℝ => 2 * π * t := by fun_prop
    exact contDiff_const.add (((Complex.ofRealCLM.contDiff.comp h2.cos).add
      ((Complex.ofRealCLM.contDiff.comp h2.sin).mul contDiff_const)).const_smul _)
  have hcircd : ∀ t, deriv circ t ≠ 0 := fun t h0 => by
    have hd := (hcircs.differentiable (by simp) t).hasDerivAt
    rw [h0] at hd
    have hdre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq
      (.of_forall fun u => ((hre u).1).symm)
    have hdim := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq
      (.of_forall fun u => ((hre u).2).symm)
    have e1 := hdre.unique (((hasDerivAt_cosTurn t).const_mul (ε / 2 / 4)).const_add _)
    have e2 := hdim.unique (((hasDerivAt_sinTurn t).const_mul (ε / 2 / 4)).const_add _)
    simp [hε.ne', Real.pi_ne_zero] at e1 e2
    exact sinTurn_ne_zero e2 e1
  let circle : SimpleClosedCurve I F :=
    { toFun := fun t => φ.symm (pl.symm (circ t))
      contMDiff_toFun := hlift hcircs hcircT
      periodic := fun t => by
        simp only [circ, show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, Real.cos_add_two_pi,
          Real.sin_add_two_pi]
      injective_mod := fun t u he => by
        have he' := pl.symm.injective (φ.symm.injOn (hTc _ (hcircT t)).1 (hTc _ (hcircT u)).1 he)
        have hc := congrArg Complex.re he'
        have hs := congrArg Complex.im he'
        rw [(hre t).1, (hre u).1] at hc
        rw [(hre t).2, (hre u).2] at hs
        obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
          (Real.Angle.cos_sin_inj (θ := 2 * π * u) (ψ := 2 * π * t)
            (mul_left_cancel₀ (by positivity : ε / 2 / 4 ≠ 0) (by linarith))
            (mul_left_cancel₀ (by positivity : ε / 2 / 4 ≠ 0) (by linarith)))
        exact ⟨k, mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (by linear_combination hk)⟩
      immersion := fun t h0 => hcircd t ((hvel hcircs hcircT t).1 h0) }
  have hringW : ∀ t, circle t ∈ W := fun t => (hTc _ (hcircT t)).2
  have hflat := IsReachable.change_heights (o := o) (A := A) hb R hE hsec circle
    (fun t => hWU (hringW t)) (m := fun t => C.point (circle t, σ / 4))
    (continuous_iff_continuousAt.2 fun t =>
      (C.contMDiffAt_point _ (hWC (hringW t)) _ hσ4.1).continuousAt.comp_of_eq
        (circle.contMDiff_toFun.continuous.continuousAt.prodMk continuousAt_const) rfl)
    (fun t => congrArg (fun y => C.point (y, σ / 4)) (circle.periodic t))
    (fun t => hpt _ (hringW t)) contDiff_bridgeHeight (contDiff_const (c := (1 / 2 : ℝ)))
    periodic_bridgeHeight (fun _ => rfl)
    (fun t => ⟨(bridgeHeight_mem t).1.le, (bridgeHeight_mem t).2⟩) (fun _ => by norm_num)
    (fun j _ t u _ => ⟨(bridgeHeight_mem t).1, by norm_num⟩)
    (by
      show IsReachable o A' A L i _
      simp only [fun t => hmap _ (hringW t) _ (hη1 t)]
      exact hcircle)
  simp only [fun t => hmap _ (hringW t) _ (show |(1 / 2 : ℝ)| < 1 by norm_num)] at hflat
  -- the ball around the circle
  let pr : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (1 : ℂ) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight Complex.I
  have hpr : ∀ q, pr q = (q 0 : ℂ) + q 1 * Complex.I := fun q => by simp [pr]
  let F₀ : EuclideanSpace ℝ (Fin 3) → M := fun q =>
    C.point (φ.symm (pl.symm (pl e + pr q)), σ / 4 + q 2)
  set cube := {q : EuclideanSpace ℝ (Fin 3) | ∀ k, |q k| < ε}
  have hcubeo : IsOpen cube := by
    simp only [cube, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const
  have hz : ∀ q ∈ cube, pl e + pr q ∈ Metric.ball (pl e) ρ₀ := fun q hq => by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [hpr]
    simp
    linarith [hq 0, hq 1]
  have ha : ∀ q ∈ cube, σ / 4 + q 2 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ σ / 4 + q 2 ≠ 0 := fun q hq => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hq 2)
    rcases hσ with e | e <;> subst e <;>
      exact ⟨⟨by linarith, by linarith⟩, fun h0 => by linarith⟩
  have hy : ∀ q ∈ cube, φ.symm (pl.symm (pl e + pr q)) ∈ C.dom := fun q hq =>
    hWC (hTc _ (hint _ (hz q hq)).1).2
  have hF₀ : ∀ q ∈ cube, ContMDiffAt (𝓡 3) J ∞ F₀ q := fun q hq =>
    (C.contMDiffAt_point _ (hy q hq) _ (ha q hq).1).comp_of_eq
      ((((contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x
          (hTc _ (hint _ (hz q hq)).1).1).contMDiffAt
            (mem_interior_iff_mem_nhds.1 (hint _ (hz q hq)).2)).comp_of_eq
        (pl.symm.contDiff.comp (contDiff_const.add pr.contDiff)).contMDiff.contMDiffAt rfl).prodMk
        (show ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => σ / 4 + q 2 by
          fun_prop).contMDiff.contMDiffAt) rfl
  let G : M → ℂ × ℝ := fun m => (pl (φ (p m)) - pl e, C.height m - σ / 4)
  let lin : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ :=
    pr.prod (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
  have hlin : Injective lin := fun a b hab => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
    have h01 := congrArg Complex.re h1
    have h02 := congrArg Complex.im h1
    simp [lin, hpr] at h01 h02 h2
    ext k
    fin_cases k
    exacts [h01, h02, h2]
  have hGF : ∀ q ∈ cube, G (F₀ q) = lin q := fun q hq => by
    simp only [G, F₀, C.proj_point _ (hy q hq) _ (ha q hq).1,
      C.height_point _ (hy q hq) _ (ha q hq).1, hback _ (hint _ (hz q hq)).1, pl.apply_symm_apply,
      add_sub_cancel_left]
    rfl
  have hFinj : InjOn F₀ cube := fun a ha' b hb' e =>
    hlin (by rw [← hGF a ha', ← hGF b hb', e])
  have hFbij : ∀ q ∈ cube, Bijective (mfderiv (𝓡 3) J F₀ q) := fun q hq => by
    obtain ⟨hp, -⟩ := hb
    have hpF : p (F₀ q) = φ.symm (pl.symm (pl e + pr q)) :=
      C.proj_point _ (hy q hq) _ (ha q hq).1
    have hG : MDifferentiableAt J 𝓘(ℝ, ℂ × ℝ) G (F₀ q) := by
      have h1 : MDifferentiableAt J 𝓘(ℝ, ℂ) (fun m => pl (φ (p m)) - pl e) (F₀ q) :=
        ((pl.differentiableAt.sub_const (pl e)).mdifferentiableAt.comp _
          ((mdifferentiableAt_extChartAt (I := I) (by
            rw [hpF]; exact hsrc _ (hint _ (hz q hq)).1)).comp _ (hp.mdifferentiableAt (by simp))))
      have h2 : MDifferentiableAt J 𝓘(ℝ) (fun m => C.height m - σ / 4) (F₀ q) :=
        (differentiableAt_id.sub_const (σ / 4)).mdifferentiableAt.comp _
          ((C.contMDiffAt_height _ (by rw [hpF]; exact hy q hq)).mdifferentiableAt (by simp))
      exact h1.prodMk_space h2
    have hd := mfderiv_comp q hG ((hF₀ q hq).mdifferentiableAt (by simp))
    rw [Filter.EventuallyEq.mfderiv_eq (eventually_of_mem (hcubeo.mem_nhds hq) hGF :
        G ∘ F₀ =ᶠ[𝓝 q] lin),
      mfderiv_eq_fderiv, lin.fderiv] at hd
    have hinj : Injective (mfderiv (𝓡 3) J F₀ q) := fun a b hab => hlin
      ((DFunLike.congr_fun hd a).trans ((congrArg (mfderiv J 𝓘(ℝ, ℂ × ℝ) G (F₀ q)) hab).trans
        (DFunLike.congr_fun hd b).symm))
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] E' := mfderiv (𝓡 3) J F₀ q
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by rw [hE, finrank_euclideanSpace_fin])).1 hinj⟩
  obtain ⟨ν, hν, hpos⟩ := exists_sign_isPositiveEmbedding o (F := F₀) hε
    (fun q hq => (hF₀ q hq).contMDiffWithinAt) hFinj hFbij
  refine IsReachable.mk_trivialCircle hE hflat
    (hpos (ε / 4) (ε / 4) (by linarith) (by linarith) (by linarith) (by linarith)) ?_ ?_
  · ext z
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨!₂[Real.cos (2 * π * t) / 2, Real.sin (2 * π * t) / 2, 0], ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp
        linear_combination Real.cos_sq_add_sin_sq (2 * π * t) / 4
      · simp
      · intro k
        fin_cases k <;> simp [abs_div] <;>
          linarith [Real.abs_cos_le_one (2 * π * t), Real.abs_sin_le_one (2 * π * t)]
      · have hmem : (!₂[Real.cos (2 * π * t) / 2, Real.sin (2 * π * t) / 2, 0] :
            EuclideanSpace ℝ (Fin 3)) ∈ modelBox := fun k => by
          fin_cases k <;> simp [abs_div] <;>
            linarith [Real.abs_cos_le_one (2 * π * t), Real.abs_sin_le_one (2 * π * t)]
        rw [Function.comp_apply, boxMap_of_mem hmem]
        simp only [F₀, circle, circ, hpr]
        congr 2
        · congr 2
          simp [Complex.real_smul]
          ring
        · simp
          ring
    · rintro ⟨q, ⟨⟨h1, h2⟩, hq⟩, rfl⟩
      let w : ℂ := ⟨q 0, q 1⟩
      have hw : ‖w‖ = 1 / 2 := by
        rw [Complex.norm_def, Complex.normSq_mk, show q 0 * q 0 + q 1 * q 1 = (1 / 2) ^ 2 by
          linear_combination h1, Real.sqrt_sq (by norm_num)]
      have hcs : q 0 = Real.cos (Complex.arg w) / 2 ∧ q 1 = Real.sin (Complex.arg w) / 2 := by
        have e1 := Complex.norm_mul_cos_arg w
        have e2 := Complex.norm_mul_sin_arg w
        rw [hw] at e1 e2
        constructor
        · show w.re = _; linarith
        · show w.im = _; linarith
      refine ⟨Complex.arg w / (2 * π), ?_⟩
      rw [Function.comp_apply, boxMap_of_mem hq]
      simp only [F₀, circle, circ, hpr]
      rw [show 2 * π * (Complex.arg w / (2 * π)) = Complex.arg w by field_simp]
      congr 2
      · congr 2
        simp [Complex.real_smul, hcs.1, hcs.2]
        ring
      · simp [h2]
        ring
  · rintro j hj t ⟨q, hq, he⟩
    have hq' : boxMap (ε / 4) (ν * (ε / 4)) q ∈ cube := fun k => by
      obtain ⟨a, b, c⟩ := abs_boxMap_lt (δ := ε / 4) (μ := ν * (ε / 4)) (by positivity)
        (by rcases hν with e | e <;> simp [e, hε.ne']) q
      rw [abs_of_pos (show 0 < ε / 4 by positivity)] at a b
      rw [show |ν * (ε / 4)| = ε / 4 by
        rw [abs_mul, abs_of_pos (show 0 < ε / 4 by positivity)]
        rcases hν with e | e <;> simp [e]] at c
      fin_cases k
      exacts [a.trans_le (by linarith), b.trans_le (by linarith), c.trans_le (by linarith)]
    have hC := congrArg C.height he
    rw [Function.comp_apply] at he hC
    have hpe : p (L.curve j t) ∈ C.dom := by
      rw [← he, C.proj_point _ (hy _ hq') _ (ha _ hq').1]; exact hy _ hq'
    rw [hsec j hj t, C.height_section _ hpe, C.height_point _ (hy _ hq') _ (ha _ hq').1] at hC
    exact (ha _ hq').2 hC

/-- **Trivial circles.** A component that is a curve of the zero section bounding a disc there may
be omitted from a link of the zero section, at the cost of `-A² - A⁻²` and a power of `-A³`. -/
theorem mk_boundsDisc_isFramingMultiple (c : SimpleClosedCurve I F) (hc : c.BoundsDisc)
    (hi : ∀ t, L.curve i t = s (c t)) :
    IsFramingMultiple o A' A (SkeinModule.mk o A' A L)
      (-((A : A') ^ 2 + (↑A⁻¹ : A') ^ 2) • SkeinModule.mk o A' A (L.omitComponent i)) := by
  classical
  obtain ⟨C, hC⟩ := hb.exists_fibreChart (c 0)
  obtain ⟨W, hWo, hxW, hWC, hWU'⟩ := hb.exists_sideHeight_of_fibreChart C hC
  set φ := extChartAt I (c 0) with hφ
  have hsymm : φ.symm ⁻¹' W ∈ 𝓝[Set.range I] φ (c 0) :=
    (contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) (c 0)
      (mem_extChartAt_target (c 0))).continuousWithinAt.preimage_mem_nhdsWithin
      (hWo.mem_nhds (by rw [extChartAt_to_inv]; exact hxW))
  obtain ⟨r, hr, hT⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem (extChartAt_target_mem_nhdsWithin (I := I) (c 0)) hsymm)
  have hbox : φ.source ∩ φ ⁻¹' Metric.ball (φ (c 0)) r ∩ W ∈ 𝓝 (c 0) :=
    inter_mem (inter_mem (extChartAt_source_mem_nhds (I := I) (c 0))
      ((continuousAt_extChartAt (I := I) (c 0)).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)))
      (hWo.mem_nhds hxW)
  obtain ⟨μ, Γ, hμ, hμd, hμ1, hΓ, hΓper, hΓ0, hΓbr, hΓ1⟩ := c.exists_shrinkingLoop hc hbox
  -- the deformation inside a compact part
  set Γ' : ℝ × ℝ → F := fun q => Γ (Real.smoothTransition q.1, q.2) with hΓ'
  have hΓ's : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Γ' := hΓ.comp
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  obtain ⟨U, hKU, hWU, R, hstd⟩ := hWU' (Γ '' (Icc 0 1 ×ˢ Icc 0 1))
    ((isCompact_Icc.prod isCompact_Icc).image hΓ.continuous)
  have hΓU : ∀ q, Γ' q ∈ U := fun q => hKU ⟨(Real.smoothTransition q.1, Int.fract q.2),
    ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by
    rw [Int.fract]; simpa [hΓ'] using (hΓper _).sub_int_mul_eq ⌊q.2⌋ (x := q.2)⟩
  have h1 : ∀ t, Γ' (1, t) ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ (c 0)) r ∩ W := fun t => by
    simpa [hΓ', Real.smoothTransition.one] using hΓ1 t
  obtain ⟨m, hm, hmper, hmp⟩ := hb.exists_sideLift R hΓ's.continuous (fun a t => hΓper _ t) hΓU
    (C := C) (a₁ := 1) fun t => hWC (h1 t).2
  -- a parameter that runs quickly through a short arc
  have hc' : ∀ t, Γ' (0, t) = c (μ t) := fun t => by
    rw [hΓ']; simp only [Real.smoothTransition.zero]; exact hΓ0 t
  have hclear : ∀ j, j ≠ i → ∀ t u, c t ≠ p (L.curve j u) := fun j hj t u e => hj
    (L.isFramedLinkBand.injective j i u t (by
      show L.curve j u = L.curve i t
      rw [hi, e, ← hsec j hj u])).1
  have hνd : ∀ a t, HasDerivAt (fun u => (1 - Real.smoothTransition a) * u +
      Real.smoothTransition a * μ u)
      ((1 - Real.smoothTransition a) + Real.smoothTransition a * deriv μ t) t := fun a t =>
    (((hasDerivAt_id' t).const_mul (1 - Real.smoothTransition a)).add
      ((hμ.contDiff.differentiable (by simp) t).hasDerivAt.const_mul
        (Real.smoothTransition a))).congr_deriv (by ring)
  have hνpos : ∀ a t, 0 < (1 - Real.smoothTransition a) + Real.smoothTransition a * deriv μ t := by
    intro a t
    rcases (Real.smoothTransition.le_one a).eq_or_lt with e | e
    · rw [e]; linarith [hμd t]
    · nlinarith [mul_nonneg (Real.smoothTransition.nonneg a) (hμd t).le]
  have hν1 : ∀ a t, (1 - Real.smoothTransition a) * (t + 1) + Real.smoothTransition a * μ (t + 1) =
      (1 - Real.smoothTransition a) * t + Real.smoothTransition a * μ t + 1 := fun a t => by
    rw [hμ1]; ring
  have hνc : ∀ a, SimpleClosedCurve.IsParameterChange fun u =>
      (1 - Real.smoothTransition a) * u + Real.smoothTransition a * μ u := fun a =>
    ⟨(contDiff_const.mul contDiff_id).add (contDiff_const.mul hμ.contDiff),
      fun t => by rw [(hνd a t).deriv]; exact (hνpos a t).ne', 1, .inl rfl,
      fun t => by simpa using hν1 a t⟩
  have hre := (isReachable_self (o := o) (R := A') (A := A) L i).of_family hE
    (K := fun q : ℝ × ℝ => L.curve i
      ((1 - Real.smoothTransition q.1) * q.2 + Real.smoothTransition q.1 * μ q.2))
    ((L.contMDiff_curve i).comp (((contDiff_const.sub (Real.smoothTransition.contDiff.comp
      contDiff_fst)).mul contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (hμ.contDiff.comp contDiff_snd))).contMDiff)
    (fun a t => by simp only [hν1 a t, L.periodic_curve i _]) (a := 0) (b := 1)
    (fun a _ t h0 => by
      have hv := curveVelocity_comp (I := J) (γ := L.curve i) (t := t)
        ((L.contMDiff_curve i).mdifferentiableAt (by simp)) (hνd a t).differentiableAt
      rw [show curveVelocity J (L.curve i ∘ _) t = 0 from h0, (hνd a t).deriv] at hv
      have hv0 : curveVelocity J (L.curve i)
          ((1 - Real.smoothTransition a) * t + Real.smoothTransition a * μ t) = 0 :=
        (smul_eq_zero.1 hv.symm).resolve_left (hνpos a t).ne'
      refine (L.isFramedLinkBand.independent i
        ((1 - Real.smoothTransition a) * t + Real.smoothTransition a * μ t)).ne_zero 0 ?_
      simp only [Matrix.cons_val_zero]
      exact hv0)
    (fun a _ t u he => by
      obtain ⟨-, k, hk⟩ := L.isFramedLinkBand.injective i i _ _ he
      obtain ⟨d, -, hint⟩ := (hνc a).apply_add_int
      have hd : d = 1 := by
        have := hint 0 1
        simp only [Int.cast_one, zero_add, one_mul] at this
        have h' := hν1 a 0
        simp only [zero_add] at h'
        exact_mod_cast (by linarith : (d : ℝ) = 1)
      refine ⟨k, (hνc a).injective ?_⟩
      simp only [hint, hk, hd, mul_one])
    (fun a _ j hj t u he => hj (L.isFramedLinkBand.injective j i u _ he.symm).1)
    (fun t => by simp [Real.smoothTransition.zero])
    (γ' := fun t => R.map (m (0, t), 0)) fun t => by
      rw [R.map_zero _ (by rw [(hmp _).1]; exact hΓU _) (hmp _).2, (hmp _).1, hc', ← hi]
      simp [Real.smoothTransition.one]
  have hrange : ∀ t, c (μ t) ∈ U := fun t => hc' t ▸ hΓU (0, t)
  have hup := IsReachable.change_heights (o := o) (A := A) hb R hE hsec (c.reparam μ hμ) hrange
    (m := fun t => m (0, t)) (hm.comp (continuous_const.prodMk continuous_id)) (hmper 0)
    (fun t => ⟨(hmp _).1.trans (hc' t), (hmp _).2⟩) (contDiff_const (c := (0 : ℝ)))
    contDiff_bridgeHeight (fun _ => rfl) periodic_bridgeHeight (fun _ => by norm_num)
    (fun t => ⟨(bridgeHeight_mem t).1.le, (bridgeHeight_mem t).2⟩)
    (fun j hj t u e => absurd e (hclear j hj _ u)) hre
  have hfar := IsReachable.bridge_family (o := o) (A := A) hb R hE hsec hΓ's (fun a t => hΓper _ t)
    hΓU hm hmper hmp (a := 0) (b := 1) (fun a _ => hΓbr (Real.smoothTransition a)) hup
  -- the side over the chart
  obtain ⟨-, -, hps, -⟩ := id hb
  have hne : ∀ t, C.height (m (1, t)) ≠ 0 := fun t e => (hmp _).2
    ((C.height_eq_zero_iff (by rw [(hmp _).1]; exact hWC (h1 t).2) hps).1 e)
  have hcont : Continuous fun t => C.height (m (1, t)) := continuous_iff_continuousAt.2 fun t =>
    (C.contMDiffAt_height _ (by rw [(hmp _).1]; exact hWC (h1 t).2)).continuousAt.comp_of_eq
      (hm.comp (continuous_const.prodMk continuous_id)).continuousAt rfl
  have hside : ∀ t, Real.sign (C.height (m (1, t))) = Real.sign (C.height (m (1, 0))) := fun t => by
    have hiv : (0 : ℝ) ∉ uIcc (C.height (m (1, 0))) (C.height (m (1, t))) := fun h0 => by
      obtain ⟨u, -, hu⟩ := intermediate_value_uIcc hcont.continuousOn h0
      exact hne u hu
    rcases (hne 0).lt_or_gt with h | h <;> rcases (hne t).lt_or_gt with h' | h'
    · rw [Real.sign_of_neg h, Real.sign_of_neg h']
    · exact absurd (mem_uIcc_of_le h.le h'.le) hiv
    · exact absurd (mem_uIcc_of_ge h'.le h.le) hiv
    · rw [Real.sign_of_pos h, Real.sign_of_pos h']
  refine IsReachable.mk_chartBridge hb hF hE hsec R C hWU hWC hstd hr
    (σ := Real.sign (C.height (m (1, 0)))) hT
    ((hne 0).lt_or_gt.symm.imp Real.sign_of_pos Real.sign_of_neg)
    (γ := fun t => Γ' (1, t)) (hΓ's.comp (contDiff_const.prodMk contDiff_id).contMDiff)
    (fun t => hΓper _ t) (fun t => ⟨(h1 t).1.1, (h1 t).1.2⟩)
    (hΓbr (Real.smoothTransition 1)) ?_
  convert hfar using 1
  funext t
  rw [hstd _ _ (by rw [(hmp _).1]; exact (h1 t).2) (hmp _).2 (abs_lt.2
    ⟨by linarith [(bridgeHeight_mem t).1], (bridgeHeight_mem t).2⟩), (hmp _).1, hside t]

end Canon.Skein
