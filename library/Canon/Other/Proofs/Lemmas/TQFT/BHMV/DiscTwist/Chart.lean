import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Crossing.BandChart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceEmbedding
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscSlab
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscTwist.CappedTurn
import Canon.Other.Proofs.Skein.Thickening
import Mathlib.Analysis.Complex.Basic

/-!
# A round chart about a meridian disc

A slab round a meridian disc gives a positive chart of space which takes the vertical axis of the
round tube across the disc: a horizontal plane goes to a compact part of a parallel of the disc,
its circles about the axis to the circles of the disc, and the height to the place across the band.

## Main results

* `Canon.DiscPlane.exists_roundChart`
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology Real

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open LayerCrossing (squash squashSlope hasDerivAt_squash strictMono_squash abs_squash_lt
  contDiff_squash squashSlope_pos)

namespace DiscTwist

/-- The place across the band of the points at a height in the chart. -/
def across (z : ℝ) : ℝ := 2 * squash 1 (z - 1 / 2)

lemma abs_across_lt (z : ℝ) : |across z| < 2 := by
  rw [across, abs_mul, abs_two]
  linarith [abs_squash_lt one_pos (z - 1 / 2)]

lemma contDiff_across : ContDiff ℝ ∞ across :=
  contDiff_const.mul ((contDiff_squash one_pos).comp (contDiff_id.sub contDiff_const))

lemma across_injective : Injective across := fun a b h => by
  simpa using (strictMono_squash one_pos).injective (mul_left_cancel₀ two_ne_zero h)

/-- The factor by which the plane of the chart is spread. -/
def spread : ℝ := Real.exp (4 * π) * (√(13 / 4) / (3 / 2))

lemma spread_pos : 0 < spread := by unfold spread; positivity

lemma spread_le : spread ≤ Real.exp (2 * π * 3) := by
  have h : √(13 / 4) / (3 / 2) ≤ Real.exp (2 * π) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ (by norm_num), Real.sqrt_le_iff]
    constructor <;> nlinarith [Real.pi_gt_three]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact (Real.exp_le_exp.2 (by linarith [Real.pi_pos]))

/-- The two coordinates across the axis of the round tube, as a complex number. -/
def axisLinear : E3 →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj 1))

lemma axisLinear_apply (q : E3) : axisLinear q = ⟨q 0, q 1⟩ := by
  apply Complex.ext <;> simp [axisLinear, Complex.equivRealProdCLM_symm_apply]

/-- The place in the plane of a point beside the axis of the round tube. -/
def axisPoint (q : E3) : ℂ := axisLinear q - 3

lemma axisPoint_apply (q : E3) : axisPoint q = ⟨q 0 - 3, q 1⟩ := by
  apply Complex.ext <;> simp [axisPoint, axisLinear_apply]

/-- The place on the disc of a point of the chart. -/
def planarPoint (q : E3) : ℂ := spread • OpenPartialHomeomorph.univUnitBall (axisPoint q)

/-- The place in the slab of a point of the chart. -/
def slabPoint (η : ℝ) (q : E3) : ℂ × ℝ := (planarPoint q, η * across (q 2))

lemma norm_planarPoint (q : E3) :
    ‖planarPoint q‖ = spread * squash 1 √(RoundTube.axisSq q) := by
  have h : ‖axisPoint q‖ ^ 2 = RoundTube.axisSq q := by
    rw [axisPoint_apply, Complex.sq_norm, Complex.normSq_mk, RoundTube.axisSq]
    ring
  have h0 : 0 ≤ RoundTube.axisSq q := h ▸ sq_nonneg _
  rw [planarPoint, OpenPartialHomeomorph.univUnitBall_apply, squash, Real.sq_sqrt h0, norm_smul,
    norm_smul, h, Real.norm_of_nonneg spread_pos.le, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (norm_nonneg (axisPoint q)), h]
  ring

lemma norm_planarPoint_lt (q : E3) : ‖planarPoint q‖ < spread := by
  rw [norm_planarPoint]
  have := (abs_lt.1 (abs_squash_lt one_pos √(RoundTube.axisSq q))).2
  nlinarith [spread_pos]

/-- In cylindrical coordinates about the axis the place on the disc is polar. -/
lemma planarPoint_cylindrical (ρ θ z : ℝ) :
    planarPoint !₂[3 + ρ * Real.cos θ, ρ * Real.sin θ, z] =
      ((spread * squash 1 ρ : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
  have h : axisPoint !₂[3 + ρ * Real.cos θ, ρ * Real.sin θ, z] =
      (ρ : ℂ) * Complex.exp (θ * Complex.I) := by
    rw [axisPoint_apply]
    apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [planarPoint, h, OpenPartialHomeomorph.univUnitBall_apply, squash]
  simp [Complex.norm_exp_ofReal_mul_I, Complex.real_smul, sq_abs]
  ring

/-- Rotations about the axis rotate the places on the disc. -/
lemma planarPoint_axisRotation (θ : ℝ) (q : E3) :
    planarPoint (RoundTube.axisRotation θ q) = Complex.exp (θ * Complex.I) * planarPoint q := by
  have h : axisPoint (RoundTube.axisRotation θ q) = Complex.exp (θ * Complex.I) * axisPoint q := by
    rw [axisPoint_apply, axisPoint_apply]
    apply Complex.ext <;>
      simp [RoundTube.axisRotation, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
      ring
  rw [planarPoint, planarPoint, h, OpenPartialHomeomorph.univUnitBall_apply,
    OpenPartialHomeomorph.univUnitBall_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [Complex.real_smul]
  ring

lemma contDiff_slabPoint (η : ℝ) : ContDiff ℝ ∞ (slabPoint η) :=
  ((OpenPartialHomeomorph.contDiff_univUnitBall.comp
      (axisLinear.contDiff.sub contDiff_const)).const_smul spread).prodMk
    (contDiff_const.mul (contDiff_across.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))

lemma slabPoint_injective {η : ℝ} (hη : η ≠ 0) : Injective (slabPoint η) := fun q q' h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h3 := congrArg OpenPartialHomeomorph.univUnitBall.symm
    (smul_right_injective ℂ spread_pos.ne' h1)
  have hl : ∀ z : ℂ, OpenPartialHomeomorph.univUnitBall.symm
      (OpenPartialHomeomorph.univUnitBall z) = z := fun z =>
    OpenPartialHomeomorph.univUnitBall.left_inv
      (by simp [OpenPartialHomeomorph.univUnitBall_source])
  rw [hl, hl, axisPoint_apply, axisPoint_apply,
    Complex.ext_iff] at h3
  ext i
  fin_cases i
  · simpa using h3.1
  · exact h3.2
  · exact across_injective (mul_left_cancel₀ hη h2)

lemma injective_fderiv_slabPoint {η : ℝ} (hη : η ≠ 0) (q : E3) :
    Injective (fderiv ℝ (slabPoint η) q) := by
  set p2 : E3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hu := ((OpenPartialHomeomorph.contDiff_univUnitBall (E := ℂ) (n := 1)).differentiable
    (by simp) (axisPoint q)).hasFDerivAt.comp q (axisLinear.hasFDerivAt.sub_const 3)
  have hs := ((hasDerivAt_squash one_pos (q 2 - 1 / 2)).hasFDerivAt.comp q
    (p2.hasFDerivAt.sub_const (1 / 2))).const_mul 2 |>.const_mul η
  have hd : HasFDerivAt (slabPoint η) _ q := (hu.const_smul spread).prodMk hs
  rw [hd.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
  have h3 : axisLinear v = 0 := by
    refine DiscChart.injective_fderiv_univUnitBall (axisPoint q) ?_
    rw [map_zero]
    exact (smul_eq_zero.1 h1).resolve_left spread_pos.ne'
  rw [axisLinear_apply, Complex.ext_iff] at h3
  have h4 : v 2 = 0 := by
    simpa [p2, hη, (squashSlope_pos one_pos _).ne'] using h2
  ext i
  fin_cases i
  · simpa using h3.1
  · simpa using h3.2
  · simpa using h4

/-- Every place in the slab within the spread is a place of a point of the chart. -/
lemma exists_slabPoint_eq {η : ℝ} {z : ℂ} (hz : ‖z‖ < spread) {y : ℝ} (hy : |y| < 2) :
    ∃ q, planarPoint q = z ∧ η * across (q 2) = η * y := by
  obtain ⟨x, hx⟩ : ∃ x, squash 1 x = y / 2 := by
    refine ⟨OpenPartialHomeomorph.univUnitBall.symm (y / 2), ?_⟩
    refine Eq.trans ?_ (OpenPartialHomeomorph.univUnitBall.right_inv (x := y / 2) ?_)
    · simp [squash, OpenPartialHomeomorph.univUnitBall_apply, div_eq_inv_mul]
    · rw [OpenPartialHomeomorph.univUnitBall_target, Metric.mem_ball, dist_zero_right,
        Real.norm_eq_abs, abs_div, abs_two]
      linarith
  set w := OpenPartialHomeomorph.univUnitBall.symm (spread⁻¹ • z)
  have hw : OpenPartialHomeomorph.univUnitBall w = spread⁻¹ • z :=
    OpenPartialHomeomorph.univUnitBall.right_inv (by
      rwa [OpenPartialHomeomorph.univUnitBall_target, Metric.mem_ball, dist_zero_right, norm_smul,
        norm_inv, Real.norm_of_nonneg spread_pos.le, inv_mul_lt_one₀ spread_pos])
  refine ⟨!₂[3 + w.re, w.im, x + 1 / 2], ?_, ?_⟩
  · rw [planarPoint, axisPoint_apply]
    simp [hw, spread_pos.ne']
  · simp [across, hx]
    left
    ring

/-- The height on the disc of the round circle of radius `ρ` about the axis. -/
def circleHeight (ρ : ℝ) : ℝ := Real.log (spread * squash 1 ρ) / (2 * π)

lemma spread_mul_squash_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < spread * squash 1 ρ := by
  have := spread_pos
  rw [squash]
  positivity

/-- The round circles about the axis go to the circles of the disc. -/
lemma planarPoint_circle {ρ : ℝ} (hρ : 0 < ρ) (θ z : ℝ) :
    planarPoint !₂[3 + ρ * Real.cos θ, ρ * Real.sin θ, z] =
      polarExp (circleHeight ρ) (θ / (2 * π)) := by
  rw [planarPoint_cylindrical, ← Real.exp_log (spread_mul_squash_pos hρ), polarExp,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have := Real.pi_ne_zero
  simp only [circleHeight]
  push_cast
  field_simp

lemma hasDerivAt_circleHeight {ρ : ℝ} (hρ : 0 < ρ) : HasDerivAt circleHeight
    (spread * squashSlope 1 ρ / (spread * squash 1 ρ) / (2 * π)) ρ :=
  (((hasDerivAt_squash one_pos ρ).const_mul spread).log
    (spread_mul_squash_pos hρ).ne').div_const (2 * π)

lemma deriv_circleHeight_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < deriv circleHeight ρ := by
  rw [(hasDerivAt_circleHeight hρ).deriv]
  have := squashSlope_pos one_pos ρ
  have := spread_pos
  have := spread_mul_squash_pos hρ
  positivity

lemma circleHeight_three_halves : circleHeight (3 / 2) = 2 := by
  have : spread * squash 1 (3 / 2) = Real.exp (4 * π) := by
    rw [squash, spread]
    norm_num
    field_simp
  simp only [circleHeight, this, Real.log_exp]
  field_simp
  norm_num

/-- Cylindrical coordinates about the axis, round the middle of the tube. -/
def shellPoint (x : (ℝ × ℝ) × ℝ) : E3 :=
  !₂[3 + (3 / 2 + x.2) * Real.cos x.1.1, (3 / 2 + x.2) * Real.sin x.1.1, 1 / 2 + x.1.2]

lemma contDiff_shellPoint : ContDiff ℝ ∞ shellPoint := contDiff_euclidean.2 fun i => by
  fin_cases i <;> simp [shellPoint] <;> fun_prop

lemma contMDiff_shellPoint : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) ∞ shellPoint :=
  contDiff_shellPoint.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)

lemma fderiv_shellPoint_zero (w : (ℝ × ℝ) × ℝ) :
    fderiv ℝ shellPoint ((0, 0), 0) w = !₂[w.2, 3 / 2 * w.1.1, w.1.2] := by
  refine ((contDiff_shellPoint.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (show HasDerivAt (fun t : ℝ => t • w) w 0 by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w) (by simp)).unique ?_
  have ht : ∀ a : ℝ, HasDerivAt (fun t : ℝ => t * a) a 0 := fun a => by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
  refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivWithinAt_univ.1
    (hasFDerivWithinAt_euclidean.2 fun i => hasFDerivWithinAt_univ.2 ?_))
  suffices h : HasDerivAt (fun t : ℝ => shellPoint (t • w) i)
      ((!₂[w.2, 3 / 2 * w.1.1, w.1.2] : E3) i) 0 from h.hasFDerivAt.congr_fderiv (by ext; simp)
  fin_cases i
  · simpa [shellPoint] using (((ht w.2).const_add (3 / 2)).mul (ht w.1.1).cos).const_add 3
  · simpa [shellPoint] using ((ht w.2).const_add (3 / 2)).fun_mul (ht w.1.1).sin
  · simpa [shellPoint] using (ht w.1.2).const_add (1 / 2)

lemma preservesOrientationAt_shellPoint :
    PreservesOrientationAt (Skein.Torus.planeManifoldOrientation.prod ManifoldOrientation.real)
      (standardOrientation 3) shellPoint ((0, 0), 0) := by
  show PreservesOrientation
    (differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) shellPoint ((0, 0), 0)).toLinearMap
    (prodOrientation Skein.Torus.planeOrientation realOrientation) (euclideanOrientation 3)
  rw [show differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) shellPoint ((0, 0), 0) =
      fderiv ℝ shellPoint ((0, 0), 0) from by
    rw [differential, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv]
  refine Skein.Torus.preservesOrientation_of_det _ ?_
  simp [fderiv_shellPoint_zero, Matrix.det_fin_three]

/-- Thinning across and scaling along keep the orientation of the plane. -/
lemma det_fderiv_thin_pos {η : ℝ} (hη : 0 < η) (x : ℝ × ℝ) :
    0 < LinearMap.det (fderiv ℝ
      (fun x : ℝ × ℝ => (x.1 / (2 * π), η * (2 * squash 1 x.2))) x).toLinearMap := by
  have hd : HasFDerivAt (fun x : ℝ × ℝ => (x.1 / (2 * π), η * (2 * squash 1 x.2)))
      (((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((η * (2 * squashSlope 1 x.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
    refine HasFDerivAt.prodMk ?_ ?_
    · simpa [div_eq_inv_mul] using
        (hasFDerivAt_fst (p := x) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (2 * π)⁻¹
    · exact ((((hasDerivAt_squash one_pos x.2).comp_hasFDerivAt x hasFDerivAt_snd).const_mul
        2).const_mul η).congr_fderiv (by ext <;> simp [mul_comm])
  rw [hd.fderiv, ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  have := squashSlope_pos one_pos x.2
  positivity

/-- The band thinned across is a band. -/
lemma isAnnularBand_thin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
    [ChartedSpace H F] {e : ℝ × ℝ → F} (he : IsAnnularBand I e) {η : ℝ} (hη : 0 < η) :
    IsAnnularBand I (e ∘ Prod.map id (η * ·)) :=
  Band.isAnnularBand_comp_prod he (u := id) contDiff_id (fun _ => rfl) (fun x => by simp)
    (contDiff_const.mul contDiff_id) (fun x => by simpa using hη)

end DiscTwist

open DiscTwist
open Skein.Torus (planeManifoldOrientation planeOrientation)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [CompactSpace F]
  {o : ManifoldOrientation I F} {U : TopologicalSpace.Opens E3}
  {c : F × openUnitInterval → U}
  {hc : IsBoundaryCollar (Skein.thickeningOrientation o) ((standardOrientation 3).restrict U) c}
  {γ : SimpleClosedCurve I F} {d : openUnitDisc → U}

omit [I.Boundaryless] [CompactSpace F] in
/-- The heights of the circles increase. -/
lemma DiscPlane.strictMono_height (D : DiscPlane hc γ d) : StrictMono D.height :=
  fun _ _ h => Subtype.coe_lt_coe.1 (strictMono_of_deriv_pos D.deriv_height_pos h)

omit [I.Boundaryless] [CompactSpace F] in
/-- A smooth map of space which is the band times the height on a round shell preserves the
orientation at a point of it. -/
lemma DiscTwist.preservesOrientationAt_roundChart (D : DiscPlane hc γ d) {e : ℝ × ℝ → F}
    (he : IsAnnularBand I e) (hp : IsOrientationPreserving planeManifoldOrientation o e) {η : ℝ}
    (hη : 0 < η) {Γ : E3 → E3} (hΓ : ContDiff ℝ ∞ Γ)
    (hband : ∀ q σ s, 1 ≤ σ → planarPoint q = polarExp σ s →
      Γ q = c (e (s, η * across (q 2)), D.height σ)) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) Γ
      !₂[3 + 3 / 2, 0, 1 / 2] := by
  let μ : ℝ × ℝ → ℝ × ℝ := fun x => (x.1 / (2 * π), η * (2 * squash 1 x.2))
  let hgt : ℝ → openUnitInterval := fun t => D.height (circleHeight (3 / 2 + t))
  have hσd : HasDerivAt (fun t => circleHeight (3 / 2 + t))
      (deriv circleHeight (3 / 2)) 0 := by
    have h := (hasDerivAt_circleHeight (show (0 : ℝ) < 3 / 2 + 0 by norm_num)).comp_const_add
      (3 / 2) 0
    rw [← h.deriv] at h
    simpa [deriv_comp_const_add] using h
  have hhgt : HasDerivAt (fun t => (hgt t : ℝ)) _ 0 :=
    (D.contDiff_height.differentiable (by simp) _).hasDerivAt.comp (0 : ℝ) hσd
  have hhgtm : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) hgt 0 :=
    (D.contMDiff_height.mdifferentiableAt (by simp)).comp 0
      hσd.differentiableAt.mdifferentiableAt
  have hhgto : PreservesOrientationAt ManifoldOrientation.real Skein.heightOrientation hgt 0 := by
    refine PreservesOrientationAt.of_comp_left
      (ManifoldOrientation.isOrientationPreserving_restrict ManifoldOrientation.real
        openUnitInterval (hgt 0)) ?_
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) hhgtm
    show PreservesOrientation _ realOrientation realOrientation
    rw [preservesOrientation_self_iff_det_pos, differential, mfderiv_eq_fderiv,
      show Subtype.val ∘ hgt = fun t => (hgt t : ℝ) from rfl, hhgt.hasFDerivAt.fderiv,
      LinearMap.det_ring]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    exact mul_pos (D.deriv_height_pos _) (deriv_circleHeight_pos (by norm_num))
  have hμ : ContDiff ℝ ∞ μ := (contDiff_fst.div_const _).prodMk
    (contDiff_const.mul (contDiff_const.mul ((contDiff_squash one_pos).comp contDiff_snd)))
  have heo : IsOrientationPreserving planeManifoldOrientation o (e ∘ μ) :=
    he.isOrientationPreserving_comp planeOrientation hp hμ fun x => det_fderiv_thin_pos hη x
  have hem := (he.contMDiff.comp hμ.contMDiff).mdifferentiableAt (x := ((0 : ℝ), (0 : ℝ))) (n := ∞)
    (by simp)
  have hΨo : PreservesOrientationAt (planeManifoldOrientation.prod ManifoldOrientation.real)
      (standardOrientation 3) (Subtype.val ∘ c ∘ Prod.map (e ∘ μ) hgt) ((0, 0), 0) :=
    PreservesOrientationAt.comp
      ((standardOrientation 3).isOrientationPreserving_restrict U _)
      (PreservesOrientationAt.comp (hc.isOrientationPreserving _)
        (PreservesOrientationAt.prodMap (heo _) hhgto hem hhgtm)
        (hc.contMDiff.mdifferentiableAt (by simp)) (hem.prodMap hhgtm))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((hc.contMDiff.mdifferentiableAt (by simp)).comp _ (hem.prodMap hhgtm))
  have hev : Γ ∘ shellPoint =ᶠ[𝓝 ((0, 0), 0)] Subtype.val ∘ c ∘ Prod.map (e ∘ μ) hgt := by
    have hc' : ContinuousAt (fun x : (ℝ × ℝ) × ℝ => circleHeight (3 / 2 + x.2)) ((0, 0), 0) :=
      hσd.continuousAt.comp_of_eq continuousAt_snd rfl
    filter_upwards [hc'.eventually (eventually_gt_nhds (show (1 : ℝ) < circleHeight (3 / 2 + 0) by
        rw [add_zero, circleHeight_three_halves]; norm_num)),
      continuousAt_snd.eventually (eventually_gt_nhds (show -(1 : ℝ) < 0 by norm_num))] with x hx ht
    show Γ (shellPoint x) = _
    rw [hband (shellPoint x) (circleHeight (3 / 2 + x.2)) (x.1.1 / (2 * π)) hx.le
      (planarPoint_circle (by linarith) _ _)]
    simp [shellPoint, μ, hgt, across, Prod.map]
  convert PreservesOrientationAt.of_comp_right preservesOrientationAt_shellPoint (hΨo.congr hev)
    (hΓ.contMDiff.mdifferentiableAt (by simp)) (contMDiff_shellPoint.mdifferentiableAt (by simp))
    using 1
  ext i
  fin_cases i <;> simp [shellPoint]

omit [I.Boundaryless] in
/-- **Round charts.** A positive band round the curve of a meridian disc gives a positive chart of
space across the disc which, high in the collar, is the band times the height, and meets the
collar between the heights of the circles `11/10` and `3/2` only there. -/
theorem DiscPlane.exists_roundChart (D : DiscPlane hc γ d) {e : ℝ × ℝ → F}
    (he : IsAnnularBand I e) (hp : IsOrientationPreserving planeManifoldOrientation o e)
    (hcore : ∀ t, e (t, 0) = γ t) :
    ∃ (η : ℝ) (Γ : E3 → E3), 0 < η ∧ Skein.IsPositiveEmbedding (standardOrientation 3) Γ ∧
      MapsTo Γ univ (U : Set E3) ∧
      (∀ q σ s, 1 ≤ σ → planarPoint q = polarExp σ s →
        Γ q = c (e (s, η * across (q 2)), D.height σ)) ∧
      ∀ q p, Γ q = c p → p.2 ∈ Icc (D.height (11 / 10)) (D.height (3 / 2)) →
        Real.exp (2 * π) < ‖planarPoint q‖ := by
  obtain ⟨G, ε, O, hε, hO, hsub, hG, hinj, hbij, hmaps, hG0, hGband⟩ :=
    D.exists_slab he hcore (σ₁ := 1) (σ₂ := 3) one_pos
  -- the middle of the disc misses the middle heights
  set J := Icc (D.height (11 / 10)) (D.height (3 / 2))
  set C : Set E3 := Subtype.val '' (c '' ((univ : Set F) ×ˢ J))
  have hJc : IsCompact J := by
    rw [Subtype.isCompact_iff]
    convert isCompact_Icc (a := ((D.height (11 / 10) : openUnitInterval) : ℝ))
      (b := ((D.height (3 / 2) : openUnitInterval) : ℝ)) using 1
    ext x
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy,
      fun hx => ⟨⟨x, (D.height _).2.1.trans_le hx.1, hx.2.trans_lt (D.height _).2.2⟩, hx, rfl⟩⟩
  have hC : IsClosed C := (((isCompact_univ.prod hJc).image hc.contMDiff.continuous).image
    continuous_subtype_val).isClosed
  have hmono := D.strictMono_height
  have h0 : ∀ z ∈ Metric.closedBall (0 : ℂ) (Real.exp (2 * π)), G (z, 0) ∉ C := by
    rintro z hz ⟨_, ⟨⟨p, h⟩, ⟨-, hh⟩, rfl⟩, e⟩
    rw [hG0] at e
    have hh0 : D.height 0 < h := (hmono (by norm_num)).trans_le hh.1
    obtain ⟨t, rfl⟩ := D.mem_range_of_lt (p, h) hh0
      (D.range_eq ▸ ⟨z, (Subtype.ext e).symm⟩)
    obtain ⟨σ, hσ, rfl⟩ := D.exists_height h hh0
    have hσ1 : 1 < σ := lt_of_lt_of_le (by norm_num) (hmono.le_iff_le.1 hh.1)
    rw [← D.apply_polarExp σ t hσ.le] at e
    rw [← D.injective (Subtype.ext e), mem_closedBall_zero_iff, norm_polarExp,
      Real.exp_le_exp] at hz
    nlinarith [Real.pi_pos]
  obtain ⟨u, v, -, hv, hu0, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_closedBall (0 : ℂ) (Real.exp (2 * π))) (isCompact_singleton (x := (0 : ℝ)))
    (hC.isOpen_compl.preimage hG.continuous) fun x hx => by
      rw [show x = (x.1, 0) from Prod.ext rfl hx.2]
      exact h0 _ hx.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  set η := min ε δ / 2
  have hη : 0 < η := by have := lt_min hε hδ; positivity
  have hyb : ∀ q : E3, |η * across (q 2)| < min ε δ := fun q => by
    rw [abs_mul, abs_of_pos hη]
    calc η * |across (q 2)| < η * 2 := mul_lt_mul_of_pos_left (abs_across_lt _) hη
      _ = min ε δ := by simp only [η]; ring
  have hin : ∀ q, slabPoint η q ∈ O := fun q => hsub ⟨mem_closedBall_zero_iff.2
    ((norm_planarPoint_lt q).le.trans spread_le),
    abs_le.1 ((hyb q).le.trans (min_le_left _ _))⟩
  set Γ := G ∘ slabPoint η
  have hΓ : ContDiff ℝ ∞ Γ := hG.comp (contDiff_slabPoint η)
  have hband : ∀ q σ s, 1 ≤ σ → planarPoint q = polarExp σ s →
      Γ q = c (e (s, η * across (q 2)), D.height σ) := fun q σ s hσ hq => by
    show G (planarPoint q, _) = _
    rw [hq, hGband σ s _ hσ]
  refine ⟨η, Γ, hη, Skein.isPositiveEmbedding_of_isOrientationPreserving hΓ.contMDiff
    (fun q q' h => slabPoint_injective hη.ne' (hinj (hin q) (hin q') h)) fun q => ?_,
    fun q _ => hmaps (hin q), hband, fun q p e' hp' => ?_⟩
  swap
  · by_contra hle
    refine huv ⟨hu0 (mem_closedBall_zero_iff.2 (not_lt.1 hle)), hball ?_⟩
      (show G (slabPoint η q) ∈ C from ⟨c p, mem_image_of_mem c ⟨mem_univ _, hp'⟩, e'.symm⟩)
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact (hyb q).trans_le (min_le_right _ _)
  -- it is positive at one point, hence everywhere
  have hΓbij : ∀ q, Bijective (differential (𝓡 3) (𝓡 3) Γ q) := fun q => by
    rw [Skein.Closure.differential_eq_fderiv, fderiv_comp q (hG.differentiable (by simp) _)
      ((contDiff_slabPoint η).differentiable (by simp) q)]
    refine (hbij _ (hin q)).comp ⟨injective_fderiv_slabPoint hη.ne' q, ?_⟩
    exact ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (slabPoint η) q).toLinearMap) (by simp)).1
        (injective_fderiv_slabPoint hη.ne' q))
  refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => hΓ.contMDiff.contMDiffAt.of_le (by simp)) (fun y _ => hΓbij y)
    (mem_univ !₂[3 + 3 / 2, 0, 1 / 2]) ?_ (mem_univ q)
  exact preservesOrientationAt_roundChart D he hp hη hΓ hband

end Canon

end
