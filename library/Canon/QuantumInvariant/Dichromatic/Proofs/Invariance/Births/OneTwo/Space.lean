/-
The circle of a birth of indices one and two read in space.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.DiscLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Graph
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Solid
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.SmallUnknot

/-!
# The circle of a birth in space

Where the ball of radius eight of the graph coordinates is embedded in space, the tube about the
circle of the old level is a tube of framing number zero about a loop that bounds a disc in the
image of the ball.  Any tube in space has meridians framed along it.

## Main results

* `HandleCalculus.exists_ring_in_space`: the loop, its tube and its disc.
* `HandleCalculus.exists_meridian_link`: a meridian of a tube as a framed link.
-/

noncomputable section

open Set Filter Real Function Metric
open Kirby Kirby.Straightening
open scoped ContDiff Topology
open Canon (SpatialFramedLink unitPoint rimPoint)

namespace HandleCalculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The tube about the circle in the coordinates of the graph. -/
def ringCoord (p : ℝ × ℂ) : E3 := flatCoord (ringTube p)

/-- The squeezing of the plane is an immersion with the identity as its differential at zero. -/
theorem squash_immersion : (∀ w, Injective (fderiv ℝ Cerf.squash w)) ∧
    HasFDerivAt Cerf.squash (ContinuousLinearMap.id ℝ ℂ) 0 := by
  obtain ⟨g, -, -, hgd, -, hg1, -, hgD⟩ := Cerf.exists_narrowing
  exact ⟨fun w => hg1 1 le_rfl ▸ hgd 1 w, hg1 1 le_rfl ▸ hgD 1⟩

/-- The tube about the circle is smooth in the coordinates. -/
theorem contDiff_ringCoord : ContDiff ℝ ∞ ringCoord :=
  contDiff_flatCoord.comp contDiff_ringTube

/-- The graph over the coordinates is the tube. -/
theorem flatPoint_ringCoord (p : ℝ × ℂ) : flatPoint (ringCoord p) = ringTube p :=
  flatPoint_flatCoord (birthFlat_ringTube p)

/-- The tube lies in the ball of radius eight. -/
theorem norm_ringCoord_le (p : ℝ × ℂ) : ‖ringCoord p‖ ≤ 8 := by
  have h := norm_ringPoint_add_one_lt p.2
  have hs := sheet_ringPoint p.2
  have hre := abs_lt.1 ((Complex.abs_re_le_norm (ringPoint p.2 + 1)).trans_lt h)
  have him := abs_lt.1 ((Complex.abs_im_le_norm (ringPoint p.2 + 1)).trans_lt h)
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hre him
  refine (norm_flatCoord_le _).trans ?_
  have hn := Kirby.Straightening.norm_sq_eq (ringTube p)
  rw [ringTube, firstCoord_join, secondCoord_join, norm_smul, Canon.unitPoint, Circle.norm_coe,
    mul_one, Real.norm_of_nonneg (sqrt_nonneg _), sq_sqrt (by linarith : 0 ≤ sheet (ringPoint p.2)),
    Complex.sq_norm, Complex.normSq_apply, sheet] at hn
  rw [ringTube, Canon.unitPoint, sheet]
  set r := (ringPoint p.2).re
  set y := (ringPoint p.2).im
  have h1 : r ^ 2 ≤ 2 := by nlinarith
  have h2 : y ^ 2 ≤ 1 := by nlinarith
  have h3 : -r ^ 3 ≤ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ -r by linarith)]
  nlinarith [norm_nonneg (Straightening.join (ringPoint p.2)
    (√(sheet (ringPoint p.2)) • (Circle.exp (2 * π * p.1) : ℂ)))]

/-- The tube is injective up to the period. -/
theorem ringCoord_eq_imp {p q : ℝ × ℂ} (h : ringCoord p = ringCoord q) :
    p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := by
  have e := congrArg flatPoint h
  rw [flatPoint_ringCoord, flatPoint_ringCoord] at e
  have e1 := congrArg firstCoord e
  have e2 := congrArg secondCoord e
  simp only [ringTube, firstCoord_join, secondCoord_join] at e1 e2
  have hz : p.2 = q.2 := by
    simp only [ringPoint, add_right_inj] at e1
    rw [← Cerf.unsquash_squash p.2, smul_right_injective ℂ (by norm_num : (1 / 8 : ℝ) ≠ 0)
      (mul_left_cancel₀ Complex.I_ne_zero e1), Cerf.unsquash_squash]
  refine ⟨hz, ?_⟩
  rw [hz] at e2
  have e3 := smul_right_injective ℂ
    (sqrt_pos.2 (lt_trans (by norm_num) (sheet_ringPoint q.2))).ne' e2
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext e3 :
    Circle.exp (2 * π * p.1) = Circle.exp (2 * π * q.1))
  exact ⟨-m, mul_left_cancel₀ two_pi_pos.ne' (by push_cast; linear_combination -hm)⟩

/-- The derivative of the turning point of the circle. -/
theorem hasDerivAt_unitPoint (t : ℝ) :
    HasDerivAt unitPoint ((2 * π : ℝ) • (unitPoint t * Complex.I)) t := by
  have e : (unitPoint : ℝ → ℂ) = rimPoint := funext fun u => by
    rw [Canon.rimPoint_eq, unitPoint, Circle.coe_exp]
  rw [e]
  exact Canon.deriv_rimPoint t

/-- The tube is immersed. -/
theorem injective_fderiv_ringCoord (p : ℝ × ℂ) : Injective (fderiv ℝ ringCoord p) := by
  have hT : HasFDerivAt ringTube ((fderiv ℝ flatPoint (ringCoord p)).comp
      (fderiv ℝ ringCoord p)) p :=
    (((contDiff_flatPoint.differentiable (by simp) _).hasFDerivAt).comp p
      (contDiff_ringCoord.differentiable (by simp) p).hasFDerivAt).congr_of_eventuallyEq
      (.of_forall fun q => (flatPoint_ringCoord q).symm)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hline : HasDerivAt (fun r : ℝ => p + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h := hT.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  rw [ContinuousLinearMap.comp_apply, hv, map_zero] at h
  -- the plane coordinate
  have h1 := (contDiff_firstCoord.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  rw [map_zero] at h1
  have hl2 : HasDerivAt (fun r : ℝ => p.2 + r • v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add p.2
  have hs := (Cerf.contDiff_squash.differentiable (by simp) p.2).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl2 (by simp)
  have hr : HasDerivAt (fun r : ℝ => ringPoint (p.2 + r • v.2))
      (Complex.I * ((1 / 8 : ℝ) • fderiv ℝ Cerf.squash p.2 v.2)) 0 :=
    ((hs.const_smul (1 / 8 : ℝ)).const_mul Complex.I).const_add _
  have e1 := hr.unique (h1.congr_of_eventuallyEq (.of_forall fun r => by simp [ringTube]))
  have hv2 : v.2 = 0 := squash_immersion.1 p.2 (by
    rw [map_zero]
    simpa [Complex.I_ne_zero] using e1)
  -- the angle
  have h2 := (contDiff_secondCoord.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h
  rw [map_zero] at h2
  have hl1 : HasDerivAt (fun r : ℝ => p.1 + r * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
  have hu : HasDerivAt (fun r : ℝ => √(sheet (ringPoint p.2)) • unitPoint (p.1 + r * v.1))
      (√(sheet (ringPoint p.2)) • (v.1 • ((2 * π : ℝ) • (unitPoint p.1 * Complex.I)))) 0 :=
    (((hasDerivAt_unitPoint p.1).scomp_of_eq (0 : ℝ) hl1 (by simp)).const_smul
      (√(sheet (ringPoint p.2)))).congr_of_eventuallyEq (.of_forall fun r => rfl)
  have e2 := hu.unique (h2.congr_of_eventuallyEq (.of_forall fun r => by simp [ringTube, hv2]))
  have hne : √(sheet (ringPoint p.2)) ≠ 0 :=
    (sqrt_pos.2 (lt_trans (by norm_num) (sheet_ringPoint p.2))).ne'
  refine Prod.ext ?_ hv2
  simpa [hne, pi_ne_zero, Complex.I_ne_zero, unitPoint, Circle.coe_ne_zero] using e2

/-- The flat coordinates of the disc. -/
def ringDiscMap : ℂ × ℝ →L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![ContinuousLinearMap.snd ℝ ℂ ℝ,
      √(4 / 3) • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ),
      √(4 / 3) • Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)])

/-- The flat coordinates of the disc, written out. -/
theorem ringDiscMap_apply (q : ℂ × ℝ) :
    ringDiscMap q = !₂[q.2, √(4 / 3) * q.1.re, √(4 / 3) * q.1.im] := by
  ext i
  fin_cases i <;> simp [ringDiscMap]

/-- The domain of a born unknot is carried into the ball. -/
theorem norm_ringDiscMap_le {q : ℂ × ℝ} (hq : q ∈ Cerf.unknotDomain) : ‖ringDiscMap q‖ ≤ 8 := by
  have h1 := abs_lt.1 hq.2
  have e : ‖q.1‖ ^ 2 = q.1.re ^ 2 + q.1.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h2 : q.1.re ^ 2 + q.1.im ^ 2 ≤ 16 := by
    rw [← e]
    nlinarith [norm_nonneg q.1, hq.1]
  have hn : ‖ringDiscMap q‖ ^ 2 = q.2 ^ 2 + 4 / 3 * (q.1.re ^ 2 + q.1.im ^ 2) := by
    rw [ringDiscMap_apply, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, mul_pow, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    ring
  nlinarith [norm_nonneg (ringDiscMap q)]

/-- The core of the tube is the edge of the disc. -/
theorem ringCoord_core (u : ℝ) : ringCoord (u, 0) = ringDiscMap (rimPoint u, 0) := by
  have hp : ringPoint 0 = -1 := by simp [ringPoint, Cerf.squash]
  have hu : (unitPoint u : ℂ) = rimPoint u := by
    rw [Canon.rimPoint_eq, unitPoint, Circle.coe_exp]
  rw [ringCoord, ringTube, hp, sheet_neg_one, hu, ringDiscMap_apply]
  ext i
  fin_cases i <;> simp [flatCoord, Straightening.join]

/-- **The circle in space.** An embedding of the ball of radius eight carries the tube about the
circle to a tube of framing number zero about a loop bounding a disc in the image. -/
theorem exists_ring_in_space {G : E3 → E3} {U : Set E3} (hU : IsOpen U)
    (hBU : closedBall 0 8 ⊆ U) (hG : ContDiffOn ℝ ∞ G U) (hGi : InjOn G U)
    (hGd : ∀ x ∈ U, Bijective (fderiv ℝ G x)) :
    ∃ (D : SpatialFramedLink) (τ : Fin D.numComponents → ℝ × ℂ → E3), D.numComponents = 1 ∧
      (∀ i, D.framingNumber i = 0) ∧ D.toLink.HasTubeFramings τ D.framingNumber ∧
      (∀ i p, τ i p = G (ringCoord p)) ∧
      ∃ d : ℂ → E3, ContDiff ℝ ∞ d ∧ (∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) ∧
        InjOn d (closedBall 0 1) ∧ (∀ i, range (D.curve i) = d '' sphere 0 1) ∧
        ∀ z, d z ∈ G '' closedBall 0 8 := by
  have hmem : ∀ p, ringCoord p ∈ U := fun p =>
    hBU (mem_closedBall_zero_iff.2 (norm_ringCoord_le p))
  set P : ℝ × ℂ → E3 := fun p => G (ringCoord p)
  have hP : ContDiff ℝ ∞ P := hG.comp_contDiff contDiff_ringCoord hmem
  have hPd : ∀ p, HasFDerivAt P ((fderiv ℝ G (ringCoord p)).comp (fderiv ℝ ringCoord p)) p :=
    fun p => ((hG.contDiffAt (hU.mem_nhds (hmem p))).differentiableAt (by simp)).hasFDerivAt.comp p
      (contDiff_ringCoord.differentiable (by simp) p).hasFDerivAt
  have hPb : ∀ p, Bijective (fderiv ℝ P p) := fun p => by
    have hi : Injective (fderiv ℝ P p) := by
      rw [(hPd p).fderiv]
      exact (hGd _ (hmem p)).1.comp (injective_fderiv_ringCoord p)
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := (fderiv ℝ P p).toLinearMap)).1 hi⟩
  have hPper : ∀ t z, P (t + 1, z) = P (t, z) := fun t z => by
    have : unitPoint (t + 1) = unitPoint t := by
      simp only [unitPoint, mul_add, mul_one, Circle.exp_add_two_pi]
    simp only [P, ringCoord, ringTube, this]
  have hPeq : ∀ p q, P p = P q → p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := fun p q h =>
    ringCoord_eq_imp (hGi (hmem p) (hmem q) h)
  -- the disc
  have hdm : ∀ q ∈ Cerf.unknotDomain, ringDiscMap q ∈ closedBall (0 : E3) 8 := fun q hq =>
    mem_closedBall_zero_iff.2 (norm_ringDiscMap_le hq)
  set Φ : ℂ × ℝ → E3 := fun q => G (ringDiscMap q)
  have hinjD : Injective ringDiscMap := fun a b e => by
    rw [ringDiscMap_apply, ringDiscMap_apply] at e
    have e0 := congrArg (fun v : E3 => v 0) e
    have e1 := congrArg (fun v : E3 => v 1) e
    have e2 := congrArg (fun v : E3 => v 2) e
    simp at e0 e1 e2
    exact Prod.ext (Complex.ext e1 e2) e0
  have hΦd : ∀ q ∈ Cerf.unknotDomain,
      HasFDerivAt Φ ((fderiv ℝ G (ringDiscMap q)).comp ringDiscMap) q := fun q hq =>
    ((hG.contDiffAt (hU.mem_nhds (hBU (hdm q hq)))).differentiableAt (by simp)).hasFDerivAt.comp q
      ringDiscMap.hasFDerivAt
  obtain ⟨d, hd, hdimm, hdinj, hdrim, hdG⟩ := exists_squashed_disc (G := Φ)
    (hG.comp ringDiscMap.contDiff.contDiffOn fun q hq => hBU (hdm q hq))
    (fun a ha b hb e => hinjD (hGi (hBU (hdm a ha)) (hBU (hdm b hb)) e))
    fun q hq => by
      rw [(hΦd q hq).fderiv]
      exact (hGd _ (hBU (hdm q hq))).1.comp hinjD
  have hcore : ∀ t, P (t, 0) = d (rimPoint t) := fun t => by
    show G (ringCoord (t, 0)) = _
    rw [ringCoord_core, ((hdrim _ (Canon.norm_rimPoint t)).1)]
  -- the framed loop
  let L₀ : Canon.Link :=
    { numComponents := 1
      curve := fun _ t => P (t, 0)
      smooth := fun _ => hP.comp (contDiff_id.prodMk contDiff_const)
      periodic := fun _ t => hPper t 0
      deriv_ne_zero := fun _ t h => by
        have hd' := ((hP.differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ))))
        have h' : fderiv ℝ P (t, 0) (1, 0) = 0 := hd'.deriv.symm.trans h
        exact one_ne_zero (congrArg Prod.fst ((hPb _).1 (h'.trans (map_zero _).symm)))
      eq_imp := fun i j s t e => ⟨Subsingleton.elim i j, (hPeq _ _ e).2⟩ }
  have hfam : L₀.IsOpenTubeFamily fun _ => P :=
    { smooth := fun _ => hP
      periodic := fun _ => hPper
      deriv_bijective := fun _ => hPb
      eq_imp := fun i j p q e => ⟨Subsingleton.elim i j, hPeq p q e⟩
      core := fun _ _ => rfl }
  let i₀ : Fin L₀.numComponents := ⟨0, one_pos⟩
  let D : SpatialFramedLink :=
    { numComponents := 1
      curve := L₀.curve
      smooth := L₀.smooth
      periodic := L₀.periodic
      deriv_ne_zero := L₀.deriv_ne_zero
      eq_imp := L₀.eq_imp
      framing := fun i => Canon.Link.tubeVector (L := L₀) (fun _ => P) i
      isFraming := fun i => hfam.isFraming_tubeVector i }
  have hpush : ∀ i : Fin D.numComponents,
      Canon.HasPushOffLinking (D.curve i) (D.framing i) 0 := fun i => by
    show Canon.HasPushOffLinking (fun t => P (t, 0))
      (Canon.Link.tubeVector (L := L₀) (fun _ => P) i) 0
    rw [show (fun t => P (t, 0)) = fun t => d (rimPoint t) from funext hcore]
    refine Canon.hasPushOffLinking_rim_zero hd (fun z _ => hdimm z) hdinj
      (hfam.isFraming_tubeVector i).smooth (hfam.isFraming_tubeVector i).periodic fun t w h => ?_
    obtain ⟨v', hv'⟩ := (hdrim _ (Canon.norm_rimPoint t)).2 w
    have hmemr : ((rimPoint t, 0) : ℂ × ℝ) ∈ Cerf.unknotDomain :=
      ⟨by simp [Canon.norm_rimPoint], by simp⟩
    rw [hv', (hΦd _ hmemr).fderiv, Canon.Link.tubeVector, (hPd _).fderiv, ringCoord_core] at h
    simp only [ContinuousLinearMap.comp_apply] at h
    have h' := congrArg (fun v : E3 => v 0)
      ((hGd _ (hBU (hdm _ hmemr))).1 h.symm : fderiv ℝ ringCoord (t, 0) (0, 1) =
        ringDiscMap (v', 0))
    -- across the disc the tube moves at the speed one eighth
    have hl : HasDerivAt (fun r : ℝ => ((t, (r : ℂ)) : ℝ × ℂ)) ((0 : ℝ), (1 : ℂ)) 0 :=
      (hasDerivAt_const (0 : ℝ) t).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp)
    have hR := (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((contDiff_ringCoord.differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) hl (by simp))
    have hs : HasDerivAt (fun r : ℝ => (Cerf.squash (r : ℂ)).re / 8) (1 / 8) 0 := by
      have h1 := squash_immersion.2.comp_hasDerivAt_of_eq (0 : ℝ)
        (show HasDerivAt (fun r : ℝ => (r : ℂ)) 1 0 by
          simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp) (by simp)
      have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).div_const 8
      simpa using h2
    have e := hR.unique (hs.congr_of_eventuallyEq (.of_forall fun r => by
      simp [ringCoord, ringTube, ringPoint, flatCoord, Straightening.join]
      ring))
    simp only [ringDiscMap_apply] at h'
    simp at h' e
    linarith
  have hf : ∀ i, D.framingNumber i = 0 := fun i => D.framingNumber_eq_of_hasPushOffLinking i
    (hpush i)
  refine ⟨D, fun _ => P, rfl, hf, ?_, fun _ _ => rfl, d, hd, fun z _ => hdimm z, hdinj,
    fun i => ?_, fun z => ?_⟩
  · refine Canon.Link.hasTubeFramings_of_hasPushOffLinking (L := D.toLink) hfam fun i => ?_
    rw [hf i]
    exact hpush i
  · show range (fun t => P (t, 0)) = _
    rw [show (fun t => P (t, 0)) = fun t => d (rimPoint t) from funext hcore,
      ← Canon.range_rimPoint]
    exact range_comp d rimPoint
  · obtain ⟨q, hq, hq'⟩ := hdG z
    exact ⟨ringDiscMap q, hdm q hq, hq'⟩

/-- **Meridians.** A loop round a tube at a constant positive radius, framed along the tube, is a
framed link. -/
theorem exists_meridian_link {D : Canon.Link} {τ : Fin D.numComponents → ℝ × ℂ → E3}
    (h : D.IsOpenTubeFamily τ) (i : Fin D.numComponents) {c σ e : ℝ} (hc : c ≠ 0)
    (hσ : σ = 1 ∨ σ = -1) (he : e ≠ 0) :
    ∃ L : SpatialFramedLink, L.numComponents = 1 ∧
      (∀ j t, L.curve j t = τ i (0, c • unitPoint (σ * t))) ∧
      ∀ j t, L.framing j t = fderiv ℝ (τ i) (0, c • unitPoint (σ * t)) (e, 0) := by
  set γ : ℝ → ℝ × ℂ := fun t => (0, c • unitPoint (σ * t))
  have hu : ∀ t,
      HasDerivAt γ ((0 : ℝ), c • (σ • ((2 * π : ℝ) • (unitPoint (σ * t) * Complex.I)))) t :=
    fun t => (hasDerivAt_const t (0 : ℝ)).prodMk
      (((hasDerivAt_unitPoint (σ * t)).scomp_of_eq t
        (by simpa using (hasDerivAt_id t).const_mul σ) rfl).const_smul c)
  have hγ : ContDiff ℝ ∞ γ := by
    have e : γ = fun t => ((0 : ℝ), c • Complex.exp (((2 * π * (σ * t) : ℝ) : ℂ) * Complex.I)) :=
      funext fun t => by simp only [γ, unitPoint, Circle.coe_exp]
    rw [e]
    exact contDiff_const.prodMk ((((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_const.mul contDiff_id))).mul contDiff_const).cexp).const_smul c)
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hper : ∀ t, γ (t + 1) = γ t := fun t => by
    rcases hσ with rfl | rfl
    · simp only [γ, unitPoint, one_mul, mul_add, mul_one, Circle.exp_add_two_pi]
    · simp only [γ, unitPoint]
      rw [show 2 * π * (-1 * (t + 1)) = 2 * π * (-1 * t) - 2 * π by ring,
        Circle.exp_sub_two_pi]
  have hd : ∀ t, HasDerivAt (fun t => τ i (γ t))
      (fderiv ℝ (τ i) (γ t)
        ((0 : ℝ), c • (σ • ((2 * π : ℝ) • (unitPoint (σ * t) * Complex.I))))) t := fun t =>
    ((h.smooth i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hu t)
  let L : SpatialFramedLink :=
    { numComponents := 1
      curve := fun _ t => τ i (γ t)
      smooth := fun _ => (h.smooth i).comp hγ
      periodic := fun _ t => congrArg (τ i) (hper t)
      deriv_ne_zero := fun _ t h0 => by
        rw [(hd t).deriv] at h0
        have := congrArg Prod.snd ((h.deriv_bijective i _).1 (h0.trans (map_zero _).symm))
        simp [hc, hσ0, pi_ne_zero, Complex.I_ne_zero, unitPoint] at this
      eq_imp := fun a b s t h0 => ⟨Subsingleton.elim a b, by
        obtain ⟨-, h1, -⟩ := h.eq_imp _ _ _ _ h0
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext (smul_right_injective ℂ hc h1) :
          Circle.exp (2 * π * (σ * s)) = Circle.exp (2 * π * (σ * t)))
        rcases hσ with rfl | rfl
        · exact ⟨-m, mul_left_cancel₀ two_pi_pos.ne' (by push_cast; linear_combination -hm)⟩
        · exact ⟨m, mul_left_cancel₀ two_pi_pos.ne' (by linear_combination hm)⟩⟩
      framing := fun _ t => fderiv ℝ (τ i) (γ t) (e, 0)
      isFraming := fun _ =>
        { smooth := (((h.smooth i).fderiv_right (by norm_num)).comp hγ).clm_apply contDiff_const
          periodic := fun t => by simp only [hper t]
          ne_smul_deriv := fun t a h0 => by
            rw [(hd t).deriv, ← map_smul] at h0
            have := congrArg Prod.fst ((h.deriv_bijective i _).1 h0)
            simp [he] at this } }
  exact ⟨L, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end HandleCalculus

end
