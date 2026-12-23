/-
The height function of the picture of the S-move.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.CylinderCut.Charts
import Canon.DGGPR.Proofs.Spanning.Neck.CylinderCut.Maps
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.RibbonGraph.SphereGraph
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Halves

/-!
# The height of the picture

Space with the origin at the centre of the first solid torus and infinity at that of the second
is the sphere by a stereographic projection.  The height of the picture increases on every ray.
Near the origin it is the square of the distance in the coordinates of the first solid torus,
near infinity that of the second, and between them the logarithm of the distance.  An inversion
followed by a quarter turn about the second axis exchanges the two ends.

## Main definitions

* `BordismPresentation.ModularFunctor.picturePoint`, `pictureCoords`: space and the sphere.
* `BordismPresentation.ModularFunctor.spaceGauge`, `flipSpace`: the square of the distance in the
  first solid torus and the exchange of the ends.
* `BordismPresentation.ModularFunctor.pictureHeight`: the height.

## Main results

* `BordismPresentation.ModularFunctor.contDiffAt_pictureHeight`,
  `exists_hasDerivAt_pictureHeight`, `exists_hasDerivAt_pictureHeight_ray`: it is smooth and
  increases along curves on which the distance and the gauges of the ends follow, so on rays.
* `BordismPresentation.ModularFunctor.pictureHeight_mem`, `tendsto_pictureHeight_zero`,
  `tendsto_pictureHeight_atTop`: its range.
* `BordismPresentation.ModularFunctor.spaceGauge_pictureCoords_solidPoint`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter RibbonGraphB
open Metric (sphere)
open DGGPR (sqRadius)
open DGGPR.Spanning (sqRadius_smul contDiff_sqRadius)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The last axis goes to the first, the others follow, the first of them turned over. -/
def pictureIso : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := !₂[x 3, -x 0, x 1, x 2]
  invFun x := !₂[-x 1, x 2, x 3, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    congr 1
    simp
    ring

@[simp]
theorem pictureIso_apply (x : EuclideanSpace ℝ (Fin 4)) :
    pictureIso x = !₂[x 3, -x 0, x 1, x 2] :=
  rfl

theorem det_pictureIso : 0 < LinearMap.det (pictureIso.toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, LinearMap.toMatrix_apply, Fin.succAbove, Fin.castSucc]
  norm_num

/-- The point of the sphere over a point of space: the origin goes to the centre of the first
solid torus. -/
def picturePoint (v : ℝ × ℝ × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold.sphereEquiv pictureIso (Knot.stereoInv !₂[v.1, v.2.1 + 1, v.2.2])

/-- The coordinates in space of a point of the sphere other than `(1, 0, 0, 0)`. -/
def pictureCoords (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ × ℝ × ℝ :=
  let y := Knot.stereoProj (pictureIso.symm (x : EuclideanSpace ℝ (Fin 4)))
  (y 0, y 1 - 1, y 2)

theorem pictureCoords_eq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    pictureCoords x = (-(x.1 1) / (1 - x.1 0), x.1 2 / (1 - x.1 0) - 1, x.1 3 / (1 - x.1 0)) := by
  simp [pictureCoords, Knot.stereoProj, pictureIso, LinearIsometryEquiv.symm, div_eq_inv_mul]

theorem pictureCoords_picturePoint (v : ℝ × ℝ × ℝ) : pictureCoords (picturePoint v) = v := by
  simp only [pictureCoords, picturePoint, Manifold.coe_sphereEquiv,
    LinearIsometryEquiv.symm_apply_apply, Knot.stereoProj_stereoInv]
  simp

theorem picturePoint_pictureCoords {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x.1 0 ≠ 1) : picturePoint (pictureCoords x) = x := by
  set w := pictureIso.symm (x : EuclideanSpace ℝ (Fin 4)) with hw
  have hn : ‖w‖ = 1 := by rw [hw, LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.1 x.2]
  have h3 : w 3 ≠ 1 := by simpa [hw, pictureIso, LinearIsometryEquiv.symm] using hx
  refine Subtype.ext ?_
  rw [picturePoint, Manifold.coe_sphereEquiv]
  have e : !₂[(pictureCoords x).1, (pictureCoords x).2.1 + 1, (pictureCoords x).2.2] =
      Knot.stereoProj w := by
    ext i
    fin_cases i <;> simp [pictureCoords, ← hw]
  rw [e, Knot.stereoInv_stereoProj hn h3, hw, LinearIsometryEquiv.apply_symm_apply]

theorem contMDiff_picturePoint : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ picturePoint :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  ((Manifold.contMDiff_sphereEquiv pictureIso).of_le le_top).comp
    (contMDiff_stereoInv_coords.comp (f := fun v : ℝ × ℝ × ℝ => (v.1, v.2.1 + 1, v.2.2))
      (by fun_prop : ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ => (v.1, v.2.1 + 1, v.2.2)).contMDiff)

theorem preservesAt_picturePoint (v : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.sphereOrientation 3) picturePoint v := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun w => (w.1, w.2.1 + 1, w.2.2)
  have hσ : HasFDerivAt σ (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) v := by
    refine ((hasFDerivAt_id v).add_const ((0, 1, 0) : ℝ × ℝ × ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)
    simp [σ, Prod.ext_iff]
  have h := (Manifold.Orientation.preserves_iff_forall_preservesAt.1
    ((Manifold.preserves_sphereEquiv_iff 3 pictureIso).2 det_pictureIso) _).comp
    ((preserves_stereoInv_coords (σ v)).comp
      (preservesAt_space_of_det3_pos (f := σ) (q := v) (by rw [hσ.fderiv]; simp [det3]))
      (contMDiff_stereoInv_coords.mdifferentiableAt (by simp))
      hσ.differentiableAt.mdifferentiableAt)
    ((Manifold.contMDiff_sphereEquiv pictureIso).mdifferentiableAt (by simp))
    ((contMDiff_stereoInv_coords.mdifferentiableAt (by simp)).comp v
      hσ.differentiableAt.mdifferentiableAt)
  exact h

/-- The logarithm of the distance from the origin. -/
def logRadius (v : ℝ × ℝ × ℝ) : ℝ :=
  Real.log (sqRadius v) / 2

/-- The square of the distance in the first solid torus, continued over its half of the sphere. -/
def spaceGauge (v : ℝ × ℝ × ℝ) : ℝ :=
  ((sqRadius v + 2 * v.2.1) ^ 2 + 4 * v.1 ^ 2) / (4 * ((1 + v.2.1) ^ 2 + v.2.2 ^ 2)) +
    Real.sinh (bandWidth / (2 * Real.pi) * Real.arctan (v.2.2 / (1 + v.2.1))) ^ 2

/-- The exchange of the origin with infinity by the exchange of the solid tori. -/
def flipSpace (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 / sqRadius v) • (-v.2.2, v.2.1, v.1)

/-- The height between the two ends as a function of the logarithm of the distance. -/
def heightBase (L : ℝ) : ℝ :=
  L + (1 - smoothStep (-(15 / 100)) (-(7 / 100)) L) * (-(1 / 5) + L / 50 - L) +
    smoothStep 1 (11 / 10) L * (13 / 10 + (L - Real.log 2) / 50 - L)

/-- The share of the gauge in the height. -/
def gaugeWeight (L : ℝ) : ℝ :=
  1 - smoothStep (Real.log (9 / 25)) (Real.log (1 / 2)) L

/-- The height of the picture. -/
def pictureHeight (v : ℝ × ℝ × ℝ) : ℝ :=
  heightBase (logRadius v) +
    gaugeWeight (logRadius v) * (-(1 / 4) + spaceGauge v / 20 - heightBase (logRadius v)) +
    gaugeWeight (Real.log 2 - logRadius v) *
      (27 / 20 - spaceGauge (flipSpace v) / 20 - heightBase (logRadius v))

theorem sqRadius_pos {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) : 0 < sqRadius v := by
  obtain ⟨a, b, c⟩ := v
  simp only [sqRadius]
  rcases eq_or_ne a 0 with rfl | ha
  · rcases eq_or_ne b 0 with rfl | hb
    · have hc : c ≠ 0 := fun h => hv (by simp [h])
      positivity
    · positivity
  · positivity

theorem ne_zero_of_sqRadius_pos {v : ℝ × ℝ × ℝ} (h : 0 < sqRadius v) : v ≠ 0 := by
  rintro rfl
  simp [sqRadius] at h

theorem contDiffAt_logRadius {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) : ContDiffAt ℝ ∞ logRadius v :=
  (contDiff_sqRadius.contDiffAt.log (sqRadius_pos hv).ne').div_const 2

theorem logRadius_smul {t : ℝ} (ht : t ≠ 0) {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    logRadius (t • v) = Real.log t + logRadius v := by
  rw [logRadius, logRadius, sqRadius_smul, Real.log_mul (pow_ne_zero 2 ht) (sqRadius_pos hv).ne',
    Real.log_pow]
  push_cast
  ring

theorem logRadius_le_iff {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    logRadius v ≤ Real.log r ↔ sqRadius v ≤ r ^ 2 := by
  rw [logRadius, div_le_iff₀ two_pos, ← Real.log_le_log_iff (sqRadius_pos hv) (pow_pos hr 2),
    Real.log_pow, Nat.cast_ofNat, mul_comm]

theorem logRadius_lt_iff {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    logRadius v < Real.log r ↔ sqRadius v < r ^ 2 := by
  rw [logRadius, div_lt_iff₀ two_pos, ← Real.log_lt_log_iff (sqRadius_pos hv) (pow_pos hr 2),
    Real.log_pow, Nat.cast_ofNat, mul_comm]

theorem sqRadius_flipSpace {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    sqRadius (flipSpace v) = 4 / sqRadius v := by
  have h := (sqRadius_pos hv).ne'
  rw [flipSpace, sqRadius_smul, show sqRadius (-v.2.2, v.2.1, v.1) = sqRadius v by
    simp only [sqRadius]; ring]
  field_simp
  ring

theorem flipSpace_ne_zero {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) : flipSpace v ≠ 0 :=
  ne_zero_of_sqRadius_pos (by rw [sqRadius_flipSpace hv]; have := sqRadius_pos hv; positivity)

theorem logRadius_flipSpace {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    logRadius (flipSpace v) = Real.log 2 - logRadius v := by
  rw [logRadius, logRadius, sqRadius_flipSpace hv, Real.log_div four_ne_zero (sqRadius_pos hv).ne',
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

theorem flipSpace_smul {t : ℝ} (ht : t ≠ 0) {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    flipSpace (t • v) = t⁻¹ • flipSpace v := by
  have h := (sqRadius_pos hv).ne'
  simp only [flipSpace, sqRadius_smul, Prod.smul_mk, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
    Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

theorem contDiffAt_flipSpace {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) : ContDiffAt ℝ ∞ flipSpace v :=
  (contDiffAt_const.div contDiff_sqRadius.contDiffAt (sqRadius_pos hv).ne').smul
    (by fun_prop : ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ => (-w.2.2, w.2.1, w.1)).contDiffAt

/-- The bounds on the width of the band. -/
theorem bandWidth_mem : bandWidth ∈ Icc (5 / 2) (133 / 50) := by
  have h3 : √3 ≤ 1.7321 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h3' : 1.732 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hinv : bandRadius⁻¹ = 2 + √3 := by
    rw [bandRadius, inv_eq_of_mul_eq_one_right]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hb : bandWidth = 2 * Real.log (2 + √3) := by
    rw [← hinv, Real.log_inv, bandWidth]
    ring
  rw [hb, mem_Icc]
  constructor
  · have h1 : Real.exp (1 / 4) ≤ 4 / 3 := by
      have h := Real.add_one_le_exp (-(1 / 4 : ℝ))
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h
      norm_num at h ⊢
      linarith
    have h2 : Real.exp (5 / 4) ≤ 2 + √3 := by
      rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.exp_add]
      have := mul_le_mul Real.exp_one_lt_d9.le h1 (Real.exp_pos _).le (by norm_num)
      linarith
    linarith [Real.log_le_log (Real.exp_pos _) h2, Real.log_exp (5 / 4)]
  · have h : 2 + √3 ≤ Real.exp (133 / 100) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
      simp [Finset.sum_range_succ, Nat.factorial]
      linarith
    linarith [Real.log_le_log (by positivity) h, Real.log_exp (133 / 100)]

theorem bandFactor_mem :
    3 / 5 ≤ 4 * (bandWidth / (2 * Real.pi)) ^ 2 ∧ (bandWidth / (2 * Real.pi)) ^ 2 ≤ 9 / 50 := by
  have hb := bandWidth_mem
  rw [mem_Icc] at hb
  rw [div_pow]
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, Real.pi_lt_d2]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, Real.pi_gt_d2]

/-- In the ball of radius `1 / 2` the chart of the gauge is defined. -/
theorem half_le_one_add {v : ℝ × ℝ × ℝ} (hv : sqRadius v ≤ 1 / 4) : 1 / 2 ≤ 1 + v.2.1 := by
  simp only [sqRadius] at hv
  nlinarith [sq_nonneg v.1, sq_nonneg v.2.2]

theorem contDiffAt_spaceGauge {v : ℝ × ℝ × ℝ} (hv : 1 + v.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ spaceGauge v := by
  have hy : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => 1 + w.2.1) v := by fun_prop
  have hD : (4 : ℝ) * ((1 + v.2.1) ^ 2 + v.2.2 ^ 2) ≠ 0 := by positivity
  exact ((((contDiff_sqRadius.contDiffAt.add (by fun_prop)).pow 2).add (by fun_prop)).div
    (by fun_prop) hD).add ((((contDiffAt_const.mul
      ((contDiffAt_snd.snd.div hy hv).arctan)).sinh).pow 2))

theorem spaceGauge_zero : spaceGauge 0 = 0 := by
  simp [spaceGauge, sqRadius]

theorem spaceGauge_pos {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) (h : sqRadius v ≤ 1 / 4) :
    0 < spaceGauge v := by
  have hy := half_le_one_add h
  have hn := sqRadius_pos hv
  rcases eq_or_ne v.2.2 0 with hz | hz
  · refine lt_of_lt_of_le (div_pos ?_ (by positivity)) (le_add_of_nonneg_right (sq_nonneg _))
    refine lt_of_le_of_ne (by positivity) fun h0 => ?_
    simp only [sqRadius] at hn h h0
    nlinarith [sq_nonneg v.1, sq_nonneg (v.2.1 ^ 2 + 2 * v.2.1)]
  · refine lt_of_lt_of_le ?_ (le_add_of_nonneg_left (by positivity))
    have : Real.arctan (v.2.2 / (1 + v.2.1)) ≠ 0 := fun h0 => by
      rw [Real.arctan_eq_zero_iff, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · exact hz h0
      · linarith
    have := bandWidth_pos
    positivity

theorem abs_arctan_le (x : ℝ) : |Real.arctan x| ≤ |x| := by
  have key : ∀ y : ℝ, 0 ≤ y → Real.arctan y ≤ y := fun y h => by
    simpa using Real.le_tan (Real.arctan_nonneg.2 h) (Real.arctan_lt_pi_div_two y)
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.2 h)]
    exact key x h
  · rw [abs_of_nonpos h, abs_of_nonpos (Real.arctan_le_zero.2 h), ← Real.arctan_neg]
    exact key _ (neg_nonneg.2 h)

theorem spaceGauge_le {v : ℝ × ℝ × ℝ} (hv : sqRadius v ≤ 1 / 4) : spaceGauge v ≤ 59 / 100 := by
  obtain ⟨X, Y, Z⟩ := v
  have hy : 1 / 2 ≤ 1 + Y := half_le_one_add hv
  simp only [sqRadius] at hv
  set n := sqRadius ((X, Y, Z) : ℝ × ℝ × ℝ) with hn
  have hn' : X ^ 2 + Y ^ 2 + Z ^ 2 = n := by rw [hn, sqRadius]
  set x := bandWidth / (2 * Real.pi) * Real.arctan (Z / (1 + Y))
  set w := Z / (1 + Y) with hw
  have hx : x ^ 2 ≤ 9 / 50 * w ^ 2 := by
    simp only [x, mul_pow]
    exact mul_le_mul bandFactor_mem.2 (sq_le_sq.2 (abs_arctan_le _)) (sq_nonneg _) (by norm_num)
  have hw2 : w ^ 2 ≤ 1 / 2 := by
    rw [hw, div_pow, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg X]
  have hs : Real.sinh x ^ 2 ≤ 22 / 100 * w ^ 2 := by
    have h1 := Real.cosh_le_exp_half_sq (2 * x)
    rw [Real.cosh_two_mul, Real.cosh_sq] at h1
    have h2 := Real.add_one_le_exp (-(2 * x ^ 2))
    rw [Real.exp_neg, le_inv_comm₀ (by nlinarith) (Real.exp_pos _)] at h2
    rw [show (2 * x) ^ 2 / 2 = 2 * x ^ 2 by ring] at h1
    have h3 : (-(2 * x ^ 2) + 1)⁻¹ ≤ 1 + 22 / 9 * x ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by nlinarith)]
      nlinarith
    nlinarith
  have key : ((n + 2 * Y) ^ 2 + 4 * X ^ 2) * (1 + Y) ^ 2 + 22 / 25 * Z ^ 2 *
      ((1 + Y) ^ 2 + Z ^ 2) ≤ 59 / 25 * ((1 + Y) ^ 2 + Z ^ 2) * (1 + Y) ^ 2 := by
    nlinarith [sq_nonneg X, sq_nonneg Z, sq_nonneg (Y + 1 / 2),
      mul_nonneg (sub_nonneg.2 (show n ≤ 1 / 4 by linarith)) (sq_nonneg (1 + Y))]
  calc spaceGauge (X, Y, Z) ≤ ((n + 2 * Y) ^ 2 + 4 * X ^ 2) / (4 * ((1 + Y) ^ 2 + Z ^ 2)) +
        22 / 100 * w ^ 2 := by rw [spaceGauge]; gcongr
    _ ≤ 59 / 100 := by
      rw [hw, div_pow, ← mul_div_assoc, div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith

theorem div_one_add_sq_le_arctan {x : ℝ} (hx : 0 ≤ x) : x / (1 + x ^ 2) ≤ Real.arctan x := by
  have h := Real.sin_le (Real.arctan_nonneg.2 hx)
  have hc := Real.cos_le_one (Real.arctan x)
  have h0 : 0 ≤ Real.sin (Real.arctan x) := by rw [Real.sin_arctan]; positivity
  calc x / (1 + x ^ 2) = Real.sin (Real.arctan x) * Real.cos (Real.arctan x) := by
        rw [Real.sin_arctan, Real.cos_arctan, div_mul_div_comm, mul_one,
          Real.mul_self_sqrt (by positivity)]
    _ ≤ Real.arctan x := by nlinarith

theorem sq_div_le_arctan_mul (x : ℝ) : x ^ 2 / (1 + x ^ 2) ≤ Real.arctan x * x := by
  rcases le_total 0 x with h | h
  · have := mul_le_mul_of_nonneg_right (div_one_add_sq_le_arctan h) h
    rwa [div_mul_eq_mul_div, ← sq] at this
  · have := mul_le_mul_of_nonneg_right (div_one_add_sq_le_arctan (neg_nonneg.2 h)) (neg_nonneg.2 h)
    rw [Real.arctan_neg, neg_sq, div_mul_eq_mul_div, neg_mul_neg, neg_mul_neg, ← sq] at this
    exact this

theorem mul_self_le_sinh_cosh (x : ℝ) : x * x ≤ Real.sinh x * Real.cosh x * x := by
  have hc := Real.one_le_cosh x
  rcases le_total 0 x with h | h
  · have hs : x ≤ Real.sinh x := Real.self_le_sinh_iff.2 h
    exact mul_le_mul_of_nonneg_right (by nlinarith) h
  · have hs : Real.sinh x ≤ x := Real.sinh_le_self_iff.2 h
    exact mul_le_mul_of_nonpos_right (by nlinarith) h

/-- The gauge increases strictly along the rays of the ball of radius `1 / 2`. -/
theorem exists_hasDerivAt_spaceGauge_ray {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) (h : sqRadius v ≤ 1 / 4) :
    ∃ c > 0, HasDerivAt (fun t : ℝ => spaceGauge (t • v)) c 1 := by
  have hn := sqRadius_pos hv
  obtain ⟨X, Y, Z⟩ := v
  have hy : 1 / 2 ≤ 1 + Y := half_le_one_add h
  set n := sqRadius ((X, Y, Z) : ℝ × ℝ × ℝ) with hnd
  have hn' : X ^ 2 + Y ^ 2 + Z ^ 2 = n := by rw [hnd, sqRadius]
  set K := bandWidth / (2 * Real.pi) with hK
  set D := (1 + Y) ^ 2 + Z ^ 2 with hD
  have hD0 : 0 < D := by positivity
  set θ := Real.arctan (Z / (1 + Y)) with hθ
  set A := (n + 2 * Y) ^ 2 + 4 * X ^ 2
  set A' := 2 * (n + 2 * Y) * (2 * n + 2 * Y) + 8 * X ^ 2
  set D' := 2 * ((1 + Y) * Y + Z ^ 2)
  have hfun : ∀ t : ℝ, spaceGauge (t • (X, Y, Z)) =
      ((t ^ 2 * n + 2 * (t * Y)) ^ 2 + 4 * (t * X) ^ 2) / (4 * ((1 + t * Y) ^ 2 + (t * Z) ^ 2)) +
        Real.sinh (K * Real.arctan (t * Z / (1 + t * Y))) ^ 2 := fun t => by
    rw [spaceGauge, sqRadius_smul]
    rfl
  have hq : HasDerivAt (fun t : ℝ =>
      ((t ^ 2 * n + 2 * (t * Y)) ^ 2 + 4 * (t * X) ^ 2) / (4 * ((1 + t * Y) ^ 2 + (t * Z) ^ 2)))
      ((A' * (4 * D) - A * (4 * D')) / (4 * D) ^ 2) 1 := by
    have ht : ∀ a : ℝ, HasDerivAt (fun t : ℝ => t * a) a 1 := fun a => by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const a
    have h1 : HasDerivAt (fun t : ℝ => (t ^ 2 * n + 2 * (t * Y)) ^ 2 + 4 * (t * X) ^ 2) A' 1 := by
      refine (((((hasDerivAt_id (1 : ℝ)).pow 2).mul_const n).add ((ht Y).const_mul 2)).pow 2
        |>.add (((ht X).pow 2).const_mul 4)).congr_deriv ?_
      simp [A']
      ring
    have h2 : HasDerivAt (fun t : ℝ => 4 * ((1 + t * Y) ^ 2 + (t * Z) ^ 2)) (4 * D') 1 := by
      refine ((((ht Y).const_add 1).pow 2).add ((ht Z).pow 2) |>.const_mul 4).congr_deriv ?_
      simp [D']
      ring
    refine (h1.div h2 (by simp; positivity)).congr_deriv ?_
    simp [A, D]
  have hs : HasDerivAt (fun t : ℝ => Real.sinh (K * Real.arctan (t * Z / (1 + t * Y))) ^ 2)
      (2 * Real.sinh (K * θ) * Real.cosh (K * θ) * (K * (Z / D))) 1 := by
    have hv' : HasDerivAt (fun t : ℝ => t * Z / (1 + t * Y)) (Z / (1 + Y) ^ 2) 1 := by
      have ht : ∀ a : ℝ, HasDerivAt (fun t : ℝ => t * a) a 1 := fun a => by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const a
      refine ((ht Z).div ((ht Y).const_add 1) (by simp; linarith)).congr_deriv ?_
      simp
      ring
    have ha := (hv'.arctan.const_mul K).sinh.pow 2
    refine ha.congr_deriv ?_
    have : 1 + (Z / (1 + Y)) ^ 2 = D / (1 + Y) ^ 2 := by rw [hD]; field_simp
    simp only [one_mul, ← hθ, this, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
  refine ⟨_, ?_, ((hq.add hs).congr_of_eventuallyEq (Eventually.of_forall hfun))⟩
  have hb : K ^ 2 * (Z ^ 2 * (1 + Y)) / D ^ 2 ≤
      Real.sinh (K * θ) * Real.cosh (K * θ) * (K * (Z / D)) := by
    rcases eq_or_ne Z 0 with rfl | hz
    · simp
    have hKpos : 0 < K := by have := bandWidth_pos; positivity
    have h1 := mul_self_le_sinh_cosh (K * θ)
    have h2 : Z ^ 2 / D ≤ θ * (Z / (1 + Y)) := by
      refine le_of_eq_of_le ?_ (sq_div_le_arctan_mul (Z / (1 + Y)))
      rw [hD]
      field_simp
    set x := K * θ
    set P := Real.sinh x * Real.cosh x
    have hθZ : 0 < θ * Z := by
      have h2' : 0 < θ * (Z / (1 + Y)) := lt_of_lt_of_le (by positivity) h2
      rw [← mul_div_assoc] at h2'
      exact (div_pos_iff_of_pos_right (by linarith)).1 h2'
    have h4 : K * (θ * Z) ≤ P * Z := by
      have e : P * Z - K * (θ * Z) = (P * x - x * x) * (θ * Z) / (K * θ ^ 2) := by
        have hθ0 : θ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hθZ; exact lt_irrefl _ hθZ
        simp only [x]
        field_simp
      refine sub_nonneg.1 ?_
      rw [e]
      exact div_nonneg (mul_nonneg (sub_nonneg.2 h1) hθZ.le) (by positivity)
    calc K ^ 2 * (Z ^ 2 * (1 + Y)) / D ^ 2 = K ^ 2 / D * (Z ^ 2 / D * (1 + Y)) := by
          field_simp
      _ ≤ K ^ 2 / D * (θ * Z) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc Z ^ 2 / D * (1 + Y) ≤ θ * (Z / (1 + Y)) * (1 + Y) :=
                mul_le_mul_of_nonneg_right h2 (by linarith)
            _ = θ * Z := by field_simp
      _ = K / D * (K * (θ * Z)) := by ring
      _ ≤ K / D * (P * Z) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = P * (K * (Z / D)) := by field_simp
  have key : 0 < A' * D - A * D' + 6 / 5 * Z ^ 2 * (1 + Y) := by
    simp only [A', A, D', hD]
    nlinarith [sq_nonneg X, sq_nonneg Z, sq_nonneg (n + 2 * Y), sq_nonneg (n + Y)]
  have hpos : 0 < (A' * D - A * D' + 8 * (K ^ 2 * (Z ^ 2 * (1 + Y)))) / (4 * D ^ 2) := by
    refine div_pos ?_ (by positivity)
    have hk := bandFactor_mem.1
    rw [← hK] at hk
    nlinarith [mul_nonneg (sub_nonneg.2 hk) (mul_nonneg (sq_nonneg Z) (by linarith : 0 ≤ 1 + Y))]
  refine hpos.trans_le ?_
  have e : (A' * D - A * D' + 8 * (K ^ 2 * (Z ^ 2 * (1 + Y)))) / (4 * D ^ 2) =
      (A' * (4 * D) - A * (4 * D')) / (4 * D) ^ 2 + 2 * (K ^ 2 * (Z ^ 2 * (1 + Y)) / D ^ 2) := by
    field_simp
    ring
  rw [e]
  linarith

theorem heightBase_of_mem {L : ℝ} (h : L ∈ Icc (-(7 / 100)) 1) : heightBase L = L := by
  rw [heightBase, smoothStep_of_ge (by norm_num) h.1, smoothStep_of_le (by norm_num) h.2]
  ring

theorem heightBase_of_le {L : ℝ} (h : L ≤ -(15 / 100)) : heightBase L = -(1 / 5) + L / 50 := by
  rw [heightBase, smoothStep_of_le (by norm_num) h,
    smoothStep_of_le (by norm_num) (by linarith)]
  ring

theorem heightBase_of_ge {L : ℝ} (h : 11 / 10 ≤ L) :
    heightBase L = 13 / 10 + (L - Real.log 2) / 50 := by
  rw [heightBase, smoothStep_of_ge (by norm_num) (by linarith),
    smoothStep_of_ge (by norm_num) h]
  ring

theorem contDiff_heightBase : ContDiff ℝ ∞ heightBase :=
  (contDiff_id.add ((contDiff_const.sub (contDiff_smoothStep _ _)).mul (by fun_prop))).add
    ((contDiff_smoothStep _ _).mul (by fun_prop))

theorem deriv_heightBase_pos (L : ℝ) : 0 < deriv heightBase L := by
  set u := smoothStep (-(15 / 100)) (-(7 / 100))
  set o := smoothStep 1 (11 / 10)
  have hu : HasDerivAt u (deriv u L) L :=
    ((contDiff_smoothStep _ _).differentiable (by simp) L).hasDerivAt
  have ho : HasDerivAt o (deriv o L) L :=
    ((contDiff_smoothStep _ _).differentiable (by simp) L).hasDerivAt
  have hA : HasDerivAt (fun L : ℝ => -(1 / 5) + L / 50 - L) (1 / 50 - 1) L :=
    (((hasDerivAt_id L).div_const 50).const_add _).sub (hasDerivAt_id L)
  have hB : HasDerivAt (fun L : ℝ => 13 / 10 + (L - Real.log 2) / 50 - L) (1 / 50 - 1) L :=
    ((((hasDerivAt_id L).sub_const _).div_const 50).const_add _).sub (hasDerivAt_id L)
  have hd : HasDerivAt heightBase _ L :=
    ((hasDerivAt_id L).add ((hu.const_sub 1).mul hA)).add (ho.mul hB)
  rw [hd.deriv]
  have h1 : 0 ≤ -deriv u L * (-(1 / 5) + L / 50 - L) := by
    rcases lt_or_ge L (-(15 / 100)) with h | h
    · rw [deriv_smoothStep_of_lt (by norm_num) h]
      simp
    · exact mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.2 (deriv_smoothStep_nonneg (by norm_num) L)) (by linarith)
  have h2 : 0 ≤ deriv o L * (13 / 10 + (L - Real.log 2) / 50 - L) := by
    rcases lt_or_ge (11 / 10) L with h | h
    · rw [deriv_smoothStep_of_gt (by norm_num) h]
      simp
    · exact mul_nonneg (deriv_smoothStep_nonneg (by norm_num) L)
        (by linarith [Real.log_two_lt_d9])
  have h3 : 0 ≤ u L := smoothStep_nonneg _ _ _
  have h4 : o L ≤ 1 := smoothStep_le_one _ _ _
  have h5 : o L = 0 ∨ u L = 1 := by
    rcases le_total L 1 with h | h
    · exact Or.inl (smoothStep_of_le (by norm_num) h)
    · exact Or.inr (smoothStep_of_ge (by norm_num) (by linarith))
  rcases h5 with h5 | h5 <;> rw [h5] at * <;> linarith

theorem monotone_heightBase : Monotone heightBase :=
  (strictMono_of_deriv_pos deriv_heightBase_pos).monotone

theorem log_marks :
    -(128 / 125) < Real.log (9 / 25) ∧ Real.log (1 / 2) = -Real.log 2 ∧
      Real.log (9 / 25) < Real.log (1 / 2) := by
  refine ⟨?_, by rw [one_div, Real.log_inv], Real.log_lt_log (by norm_num) (by norm_num)⟩
  rw [Real.lt_log_iff_exp_lt (by norm_num), Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _)
    (by norm_num), show (128 / 125 : ℝ) = 1 + 3 / 125 by norm_num, Real.exp_add]
  calc ((9 : ℝ) / 25)⁻¹ < 2.7182818283 * (3 / 125 + 1) := by norm_num
    _ ≤ Real.exp 1 * Real.exp (3 / 125) := mul_le_mul Real.exp_one_gt_d9.le
        (Real.add_one_le_exp _) (by norm_num) (Real.exp_pos _).le

theorem gaugeWeight_of_ge {L : ℝ} (h : Real.log (1 / 2) ≤ L) : gaugeWeight L = 0 := by
  rw [gaugeWeight, smoothStep_of_ge log_marks.2.2 h, sub_self]

theorem gaugeWeight_of_le {L : ℝ} (h : L ≤ Real.log (9 / 25)) : gaugeWeight L = 1 := by
  rw [gaugeWeight, smoothStep_of_le log_marks.2.2 h, sub_zero]

/-- Below the middle the height sees only the lower gauge. -/
theorem pictureHeight_of_le {v : ℝ × ℝ × ℝ} (h : logRadius v ≤ 2 * Real.log 2) :
    pictureHeight v = heightBase (logRadius v) + gaugeWeight (logRadius v) *
      (-(1 / 4) + spaceGauge v / 20 - heightBase (logRadius v)) := by
  rw [pictureHeight, gaugeWeight_of_ge (L := Real.log 2 - logRadius v)
    (by linarith [log_marks.2.1]), zero_mul, add_zero]

theorem pictureHeight_eq_heightBase {v : ℝ × ℝ × ℝ}
    (h : logRadius v ∈ Icc (Real.log (1 / 2)) (2 * Real.log 2)) :
    pictureHeight v = heightBase (logRadius v) := by
  rw [pictureHeight_of_le h.2, gaugeWeight_of_ge h.1, zero_mul, add_zero]

/-- **The exact zone**: near the origin the height is the gauge. -/
theorem pictureHeight_eq_spaceGauge {v : ℝ × ℝ × ℝ} (h : logRadius v ≤ Real.log (9 / 25)) :
    pictureHeight v = -(1 / 4) + spaceGauge v / 20 := by
  rw [pictureHeight_of_le (by linarith [log_marks.2.1, log_marks.2.2, Real.log_two_gt_d9]),
    gaugeWeight_of_le h]
  ring

/-- **The mirror**: near infinity the height is that of the exchanged point, turned over. -/
theorem pictureHeight_flipSpace {v : ℝ × ℝ × ℝ} (hv : v ≠ 0)
    (h : 11 / 10 ≤ logRadius v) : pictureHeight v = 11 / 10 - pictureHeight (flipSpace v) := by
  have h2 := Real.log_two_lt_d9
  rw [pictureHeight, pictureHeight_of_le
    (by rw [logRadius_flipSpace hv]; linarith [Real.log_two_gt_d9]),
    gaugeWeight_of_ge (L := logRadius v) (by linarith [log_marks.2.1, Real.log_two_gt_d9]),
    logRadius_flipSpace hv, heightBase_of_ge h, heightBase_of_le (by linarith)]
  ring

theorem contDiffAt_pictureHeight_of_lt {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) (h : logRadius v < 0) :
    ContDiffAt ℝ ∞ pictureHeight v := by
  have hev : ∀ᶠ w in 𝓝 v, logRadius w < 0 :=
    (contDiffAt_logRadius hv).continuousAt.eventually (Iio_mem_nhds h)
  have hy : 1 + v.2.1 ≠ 0 := by
    have hn := (logRadius_lt_iff hv one_pos).1 (by rwa [Real.log_one])
    simp only [sqRadius] at hn
    intro h0
    nlinarith [sq_nonneg v.1, sq_nonneg v.2.2, show v.2.1 = -1 by linarith]
  have hb := contDiff_heightBase.contDiffAt.comp v (contDiffAt_logRadius hv)
  have hw : ContDiffAt ℝ ∞ (fun w => gaugeWeight (logRadius w)) v :=
    contDiffAt_const.sub ((contDiff_smoothStep _ _).contDiffAt.comp v (contDiffAt_logRadius hv))
  refine (show ContDiffAt ℝ ∞ (fun w => heightBase (logRadius w) + gaugeWeight (logRadius w) *
      (-(1 / 4) + spaceGauge w / 20 - heightBase (logRadius w))) v from hb.add (hw.mul
        ((contDiffAt_const.add ((contDiffAt_spaceGauge hy).div_const 20)).sub
          hb))).congr_of_eventuallyEq ?_
  filter_upwards [hev] with w hw
  exact pictureHeight_of_le (by linarith [Real.log_two_gt_d9])

theorem contDiffAt_pictureHeight {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ pictureHeight v := by
  have hL := (contDiffAt_logRadius hv).continuousAt
  by_cases h : logRadius v < 0
  · exact contDiffAt_pictureHeight_of_lt hv h
  by_cases h' : logRadius v < 2 * Real.log 2
  · refine (contDiff_heightBase.contDiffAt.comp v (contDiffAt_logRadius hv)).congr_of_eventuallyEq
      ?_
    filter_upwards [hL.eventually (Ioo_mem_nhds
      (show Real.log (1 / 2) < logRadius v by linarith [log_marks.2.1, Real.log_two_gt_d9]) h')]
      with w hw
    exact pictureHeight_eq_heightBase ⟨hw.1.le, hw.2.le⟩
  · have hF : logRadius (flipSpace v) < 0 := by
      rw [logRadius_flipSpace hv]
      linarith [Real.log_two_gt_d9]
    refine (show ContDiffAt ℝ ∞ (fun w => 11 / 10 - pictureHeight (flipSpace w)) v from
      contDiffAt_const.sub ((contDiffAt_pictureHeight_of_lt (flipSpace_ne_zero hv) hF).comp v
        (contDiffAt_flipSpace hv))).congr_of_eventuallyEq ?_
    filter_upwards [hL.eventually (Ioi_mem_nhds
      (show 11 / 10 < logRadius v by linarith [Real.log_two_gt_d9])),
      isOpen_ne.mem_nhds hv] with w hw hw0
    exact pictureHeight_flipSpace hw0 hw.le

theorem exists_hasDerivAt_pictureHeight_of_lt {c : ℝ → ℝ × ℝ × ℝ} {t a : ℝ} (ha : 0 < a)
    (hdL : HasDerivAt (fun s => logRadius (c s)) a t) (h : logRadius (c t) < 0)
    (hF : logRadius (c t) ≤ Real.log (1 / 2) →
      ∃ b > 0, HasDerivAt (fun s => spaceGauge (c s)) b t) :
    ∃ e > 0, HasDerivAt (fun s => pictureHeight (c s)) e t := by
  have hB : HasDerivAt (fun s => heightBase (logRadius (c s)))
      (deriv heightBase (logRadius (c t)) * a) t :=
    HasDerivAt.comp (h₂ := heightBase) t
      (contDiff_heightBase.differentiable (by simp) _).hasDerivAt hdL
  have hW : HasDerivAt (fun s => gaugeWeight (logRadius (c s)))
      (-(deriv (smoothStep (Real.log (9 / 25)) (Real.log (1 / 2))) (logRadius (c t)) * a)) t :=
    (HasDerivAt.comp (h₂ := smoothStep (Real.log (9 / 25)) (Real.log (1 / 2))) t
      (((contDiff_smoothStep _ _).differentiable (by simp) _).hasDerivAt) hdL).const_sub 1
  have hev : ∀ᶠ s in 𝓝 t, pictureHeight (c s) = heightBase (logRadius (c s)) +
      gaugeWeight (logRadius (c s)) *
        (-(1 / 4) + spaceGauge (c s) / 20 - heightBase (logRadius (c s))) := by
    filter_upwards [hdL.continuousAt.eventually_mem (Iio_mem_nhds
      (show logRadius (c t) < 2 * Real.log 2 by linarith [Real.log_two_gt_d9]))] with s hs
    exact pictureHeight_of_le (mem_Iio.1 hs).le
  have hb : 0 < deriv heightBase (logRadius (c t)) * a := mul_pos (deriv_heightBase_pos _) ha
  by_cases hh : logRadius (c t) ≤ Real.log (1 / 2)
  · obtain ⟨b, hb0, hG⟩ := hF hh
    have hd := (hB.add (hW.mul (((hG.div_const 20).const_add (-(1 / 4))).sub hB)))
    refine ⟨_, ?_, hd.congr_of_eventuallyEq hev⟩
    simp only [Pi.sub_apply]
    set w := gaugeWeight (logRadius (c t)) with hw
    have hw0 : 0 ≤ w := sub_nonneg.2 (smoothStep_le_one _ _ _)
    have hw1 : w ≤ 1 := sub_le_self _ (smoothStep_nonneg _ _ _)
    have h1 : 0 ≤ -(deriv (smoothStep (Real.log (9 / 25)) (Real.log (1 / 2))) (logRadius (c t)) *
        a) * (-(1 / 4) + spaceGauge (c t) / 20 - heightBase (logRadius (c t))) := by
      rcases lt_or_ge (logRadius (c t)) (Real.log (9 / 25)) with h' | h'
      · rw [deriv_smoothStep_of_lt log_marks.2.2 h']
        simp
      · refine mul_nonneg_of_nonpos_of_nonpos
          (neg_nonpos.2 (mul_nonneg (deriv_smoothStep_nonneg log_marks.2.2 _) ha.le)) ?_
        have hq : sqRadius (c t) ≤ 1 / 4 := by
          have hc0 : c t ≠ 0 := fun e => by
            rw [e, logRadius, show sqRadius (0 : ℝ × ℝ × ℝ) = 0 by simp [sqRadius],
              Real.log_zero] at hh
            linarith [log_marks.2.1, Real.log_two_gt_d9]
          have := (logRadius_le_iff hc0 (by norm_num)).1 hh
          norm_num at this ⊢
          exact this
        rw [heightBase_of_le (by linarith [log_marks.2.1, Real.log_two_gt_d9])]
        linarith [spaceGauge_le hq, log_marks.1]
    rcases eq_or_lt_of_le hw1 with e | e
    · rw [e]; linarith
    · nlinarith [mul_nonneg hw0 hb0.le]
  · refine ⟨_, hb, hB.congr_of_eventuallyEq ?_⟩
    filter_upwards [hev, hdL.continuousAt.eventually_mem (Ioi_mem_nhds (not_le.1 hh))] with s h1 h2
    rw [h1, gaugeWeight_of_ge h2.le, zero_mul, add_zero]

/-- **The height increases along a curve** on which the distance increases and, near the ends, the
two gauges follow. -/
theorem exists_hasDerivAt_pictureHeight {c : ℝ → ℝ × ℝ × ℝ} {t a : ℝ} (ha : 0 < a)
    (hdL : HasDerivAt (fun s => logRadius (c s)) a t)
    (hF : logRadius (c t) ≤ Real.log (1 / 2) →
      ∃ b > 0, HasDerivAt (fun s => spaceGauge (c s)) b t)
    (hF' : Real.log 2 - logRadius (c t) ≤ Real.log (1 / 2) →
      ∃ b < 0, HasDerivAt (fun s => spaceGauge (flipSpace (c s))) b t) :
    ∃ e > 0, HasDerivAt (fun s => pictureHeight (c s)) e t := by
  by_cases h : logRadius (c t) < 0
  · exact exists_hasDerivAt_pictureHeight_of_lt ha hdL h hF
  by_cases h' : logRadius (c t) < 2 * Real.log 2
  · refine ⟨_, mul_pos (deriv_heightBase_pos (logRadius (c t))) ha, (HasDerivAt.comp
      (h₂ := heightBase) t (contDiff_heightBase.differentiable (by simp) _).hasDerivAt
      hdL).congr_of_eventuallyEq ?_⟩
    filter_upwards [hdL.continuousAt.eventually_mem (Ioo_mem_nhds
      (show Real.log (1 / 2) < logRadius (c t) by linarith [log_marks.2.1, Real.log_two_gt_d9])
      h')] with s hs
    exact pictureHeight_eq_heightBase ⟨hs.1.le, hs.2.le⟩
  · have hev : ∀ᶠ s in 𝓝 t, c s ≠ 0 ∧ 11 / 10 ≤ logRadius (c s) := by
      filter_upwards [hdL.continuousAt.eventually_mem (Ioi_mem_nhds
        (show (11 / 10 : ℝ) < logRadius (c t) by linarith [Real.log_two_gt_d9]))] with s hs
      refine ⟨fun e => ?_, (mem_Ioi.1 hs).le⟩
      have := mem_Ioi.1 hs
      simp [e, logRadius, sqRadius] at this
      linarith
    -- the exchanged curve, run backwards
    obtain ⟨hne, -⟩ := hev.self_of_nhds
    have hr : HasDerivAt (fun s => 2 * t - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (2 * t)
    have ht : 2 * t - t = t := by ring
    obtain ⟨e, he, hd⟩ := exists_hasDerivAt_pictureHeight_of_lt
      (c := fun s => flipSpace (c (2 * t - s))) (t := t) ha
      (by
        have h1 := HasDerivAt.comp (h₂ := fun s => Real.log 2 - logRadius (c s)) t
          (by rw [ht]; exact hdL.const_sub _) hr
        refine (h1.congr_deriv (by ring)).congr_of_eventuallyEq ?_
        filter_upwards [hr.continuousAt.tendsto.eventually (show ∀ᶠ s in 𝓝 (2 * t - t),
          c s ≠ 0 ∧ 11 / 10 ≤ logRadius (c s) by rwa [ht])] with s hs
        exact logRadius_flipSpace hs.1)
      (by
        rw [ht, logRadius_flipSpace hne]
        linarith [Real.log_two_gt_d9])
      (fun hle => by
        rw [ht, logRadius_flipSpace hne] at hle
        obtain ⟨b, hb, hG⟩ := hF' hle
        refine ⟨-b, neg_pos.2 hb, ?_⟩
        have h1 := HasDerivAt.comp (h₂ := fun s => spaceGauge (flipSpace (c s))) t
          (by rw [ht]; exact hG) hr
        exact h1.congr_deriv (by ring))
    have h1 := (HasDerivAt.comp (h₂ := fun s => pictureHeight (flipSpace (c (2 * t - s)))) t
      (by rw [ht]; exact hd) hr).const_sub (11 / 10 : ℝ)
    refine ⟨e, he, (h1.congr_deriv (by ring)).congr_of_eventuallyEq ?_⟩
    filter_upwards [hev] with s hs
    rw [pictureHeight_flipSpace hs.1 hs.2, Function.comp_apply]
    congr 4
    ring

/-- **The height increases strictly on every ray.** -/
theorem exists_hasDerivAt_pictureHeight_ray {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    ∃ c > 0, HasDerivAt (fun t : ℝ => pictureHeight (t • v)) c 1 := by
  refine exists_hasDerivAt_pictureHeight one_pos ?_ (fun h => ?_) (fun h => ?_)
  · refine ((Real.hasDerivAt_log one_ne_zero).add_const (logRadius v)).congr_deriv (by norm_num)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (zero_lt_one' ℝ)] with t ht
    exact logRadius_smul ht.ne' hv
  · rw [one_smul] at h
    refine exists_hasDerivAt_spaceGauge_ray hv ?_
    have := (logRadius_le_iff hv (by norm_num)).1 h
    norm_num at this ⊢
    exact this
  · rw [one_smul, ← logRadius_flipSpace hv] at h
    have hq := (logRadius_le_iff (flipSpace_ne_zero hv) (by norm_num)).1 h
    obtain ⟨b, hb, hG⟩ := exists_hasDerivAt_spaceGauge_ray (flipSpace_ne_zero hv)
      (by norm_num at hq ⊢; exact hq)
    refine ⟨-b, neg_lt_zero.2 hb, ?_⟩
    have hi : HasDerivAt (fun t : ℝ => t⁻¹) (-1) 1 := by
      simpa using hasDerivAt_inv (one_ne_zero (α := ℝ))
    have h1 := HasDerivAt.comp (h₂ := fun t : ℝ => spaceGauge (t • flipSpace v)) 1
      (by rwa [inv_one]) hi
    refine (h1.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (zero_lt_one' ℝ)] with t ht
    rw [flipSpace_smul ht.ne' hv, Function.comp_apply]

theorem strictMonoOn_pictureHeight_ray {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    StrictMonoOn (fun t : ℝ => pictureHeight (t • v)) (Ioi 0) := by
  have hd : ∀ t : ℝ, 0 < t → ∃ c > 0, HasDerivAt (fun s : ℝ => pictureHeight (s • v)) c t := by
    intro t ht
    obtain ⟨c, hc, h⟩ := exists_hasDerivAt_pictureHeight_ray (smul_ne_zero ht.ne' hv)
    refine ⟨c * t⁻¹, by positivity, ?_⟩
    have h1 : HasDerivAt (fun s : ℝ => s * t⁻¹) t⁻¹ t := by
      simpa using (hasDerivAt_id t).mul_const t⁻¹
    have h2 := HasDerivAt.comp (h₂ := fun s : ℝ => pictureHeight (s • t • v)) t
      (by rwa [mul_inv_cancel₀ ht.ne']) h1
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [smul_smul, mul_assoc, inv_mul_cancel₀ ht.ne']
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht => (hd t ht).choose_spec.2.continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ioi] at ht
  rw [(hd t ht).choose_spec.2.deriv]
  exact (hd t ht).choose_spec.1

theorem pictureHeight_mem_of_lt {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) (h : logRadius v < 0) :
    pictureHeight v ∈ Ioo (-(1 / 4)) 0 := by
  rw [pictureHeight_of_le (by linarith [Real.log_two_gt_d9])]
  have hb0 : heightBase (logRadius v) < 0 :=
    (strictMono_of_deriv_pos deriv_heightBase_pos h).trans_le
      (heightBase_of_mem ⟨by norm_num, zero_le_one⟩).le
  by_cases hh : logRadius v ≤ Real.log (1 / 2)
  · have hq : sqRadius v ≤ 1 / 4 := by
      have := (logRadius_le_iff hv (by norm_num)).1 hh
      norm_num at this ⊢
      exact this
    have h1 := spaceGauge_le hq
    have h2 := spaceGauge_pos hv hq
    rcases le_total (logRadius v) (Real.log (9 / 25)) with h' | h'
    · rw [gaugeWeight_of_le h', one_mul]
      constructor <;> linarith
    · have hw0 : 0 ≤ gaugeWeight (logRadius v) := sub_nonneg.2 (smoothStep_le_one _ _ _)
      have hw1 : gaugeWeight (logRadius v) ≤ 1 := sub_le_self _ (smoothStep_nonneg _ _ _)
      have hb : -(9 / 40) ≤ heightBase (logRadius v) := by
        rw [heightBase_of_le (by linarith [log_marks.2.1, Real.log_two_gt_d9])]
        linarith [log_marks.1]
      constructor <;> nlinarith
  · rw [gaugeWeight_of_ge (not_le.1 hh).le, zero_mul, add_zero]
    refine ⟨?_, hb0⟩
    refine lt_of_lt_of_le ?_ (monotone_heightBase (not_le.1 hh).le)
    rw [heightBase_of_le (by linarith [log_marks.2.1, Real.log_two_gt_d9]), log_marks.2.1]
    linarith [Real.log_two_lt_d9]

/-- The height lies between the heights of the two centres. -/
theorem pictureHeight_mem {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    pictureHeight v ∈ Ioo (-(1 / 4)) (27 / 20) := by
  by_cases h : logRadius v < 0
  · obtain ⟨h1, h2⟩ := pictureHeight_mem_of_lt hv h
    exact ⟨h1, by linarith⟩
  by_cases h' : logRadius v < 2 * Real.log 2
  · rw [pictureHeight_eq_heightBase ⟨by linarith [log_marks.2.1, Real.log_two_gt_d9], h'.le⟩]
    have hlo : 0 ≤ heightBase (logRadius v) :=
      (heightBase_of_mem ⟨by norm_num, zero_le_one⟩).symm.le.trans
        (monotone_heightBase (not_lt.1 h))
    refine ⟨by linarith, lt_of_le_of_lt (monotone_heightBase h'.le) ?_⟩
    rw [heightBase_of_ge (by linarith [Real.log_two_gt_d9])]
    linarith [Real.log_two_lt_d9]
  · have hF : logRadius (flipSpace v) < 0 := by
      rw [logRadius_flipSpace hv]
      linarith [Real.log_two_gt_d9]
    obtain ⟨h1, h2⟩ := pictureHeight_mem_of_lt (flipSpace_ne_zero hv) hF
    rw [pictureHeight_flipSpace hv (by linarith [Real.log_two_gt_d9])]
    constructor <;> linarith

theorem tendsto_pictureHeight_zero {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    Tendsto (fun t : ℝ => pictureHeight (t • v)) (𝓝[>] 0) (𝓝 (-(1 / 4))) := by
  have hG : Tendsto (fun t : ℝ => -(1 / 4) + spaceGauge (t • v) / 20) (𝓝[>] 0)
      (𝓝 (-(1 / 4))) := by
    have hc : ContinuousAt (fun t : ℝ => spaceGauge (t • v)) 0 :=
      ContinuousAt.comp (g := spaceGauge)
        (by rw [zero_smul]; exact (contDiffAt_spaceGauge (by simp)).continuousAt)
        (continuous_id.smul continuous_const).continuousAt
    have := ((hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).div_const 20).const_add
      (-(1 / 4 : ℝ))
    simpa [spaceGauge_zero] using this
  refine hG.congr' ?_
  have hlog : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.log t ≤ Real.log (9 / 25) - logRadius v :=
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot _)
  filter_upwards [hlog, self_mem_nhdsWithin] with t ht ht0
  rw [pictureHeight_eq_spaceGauge]
  rw [logRadius_smul (ne_of_gt ht0) hv]
  linarith

theorem tendsto_pictureHeight_atTop {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    Tendsto (fun t : ℝ => pictureHeight (t • v)) atTop (𝓝 (27 / 20)) := by
  have h := ((tendsto_pictureHeight_zero (flipSpace_ne_zero hv)).comp
    tendsto_inv_atTop_nhdsGT_zero).const_sub (11 / 10 : ℝ)
  rw [show (11 / 10 : ℝ) - -(1 / 4) = 27 / 20 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (11 / 10 - logRadius v))] with t ht ht'
  rw [pictureHeight_flipSpace (smul_ne_zero ht.ne' hv) (by rw [logRadius_smul ht.ne' hv]; linarith),
    flipSpace_smul ht.ne' hv]
  rfl

theorem sqRadius_pictureCoords {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x.1 0 ≠ 1) :
    sqRadius (pictureCoords x) = 2 * (1 - x.1 2) / (1 - x.1 0) := by
  have h := Knot.norm_sq_eq_sum_four (x : EuclideanSpace ℝ (Fin 4))
  rw [mem_sphere_zero_iff_norm.1 x.2] at h
  have hd : 1 - x.1 0 ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  rw [pictureCoords_eq, sqRadius]
  field_simp
  linear_combination -h

/-- The exchange of the ends is the exchange of the solid tori. -/
theorem flipSpace_pictureCoords {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x.1 0 ≠ 1)
    (hx' : x.1 2 ≠ 1) :
    flipSpace (pictureCoords x) =
      pictureCoords ((Manifold.sphereEquiv swapTori).symm x) := by
  have hd : 1 - x.1 0 ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have hd' : 1 - x.1 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hx')
  rw [flipSpace, sqRadius_pictureCoords hx, pictureCoords_eq, pictureCoords_eq,
    Manifold.sphereEquiv_symm, Manifold.coe_sphereEquiv]
  simp only [swapTori, LinearIsometryEquiv.symm, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> field_simp
  ring

theorem spaceGauge_pictureCoords {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x.1 0 ≠ 1)
    (hx' : 0 < x.1 2) :
    spaceGauge (pictureCoords x) = (x.1 0 ^ 2 + x.1 1 ^ 2) / (x.1 2 ^ 2 + x.1 3 ^ 2) +
      Real.sinh (bandWidth / (2 * Real.pi) * Real.arctan (x.1 3 / x.1 2)) ^ 2 := by
  have hd : 1 - x.1 0 ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have h3 : x.1 2 ^ 2 + x.1 3 ^ 2 ≠ 0 := by positivity
  rw [spaceGauge, sqRadius_pictureCoords hx, pictureCoords_eq]
  congr 1
  · have e1 : (2 * (1 - x.1 2) / (1 - x.1 0) + 2 * (x.1 2 / (1 - x.1 0) - 1)) ^ 2 +
        4 * (-(x.1 1) / (1 - x.1 0)) ^ 2 =
        4 * (x.1 0 ^ 2 + x.1 1 ^ 2) / (1 - x.1 0) ^ 2 := by
      field_simp
      ring
    have e2 : 4 * ((1 + (x.1 2 / (1 - x.1 0) - 1)) ^ 2 + (x.1 3 / (1 - x.1 0)) ^ 2) =
        4 * (x.1 2 ^ 2 + x.1 3 ^ 2) / (1 - x.1 0) ^ 2 := by
      field_simp
      ring
    rw [e1, e2, div_div_div_cancel_right₀ (pow_ne_zero 2 hd), mul_div_mul_left _ _ four_ne_zero]
  · simp only [add_sub_cancel]
    rw [div_div_div_cancel_right₀ hd]

/-- **The gauge is the square of the distance in the solid torus.** -/
theorem spaceGauge_pictureCoords_solidPoint {p : ℝ × ℝ × ℝ} (hp : |bandHeight p.2.2| < 1 / 4) :
    spaceGauge (pictureCoords (solidPoint p)) = sqRadius p := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hp
  have hang : solidAngle p ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [solidAngle]
    constructor <;> nlinarith [Real.pi_pos]
  have hc := Real.cos_pos_of_mem_Ioo hang
  have hs := solidScale_pos p
  have e : (solidPoint p).1 2 = (solidScale p)⁻¹ * Real.cos (solidAngle p) := by
    simp [coe_solidPoint, solidDir]
  have e' : (solidPoint p).1 3 = (solidScale p)⁻¹ * Real.sin (solidAngle p) := by
    simp [coe_solidPoint, solidDir]
  have h2' : 0 < (solidPoint p).1 2 := by rw [e]; positivity
  have h0 : (solidPoint p).1 0 ≠ 1 := fun h => by
    have hn := Knot.norm_sq_eq_sum_four ((solidPoint p).1)
    rw [mem_sphere_zero_iff_norm.1 (solidPoint p).2, h] at hn
    nlinarith [sq_nonneg ((solidPoint p).1 1), sq_nonneg ((solidPoint p).1 3)]
  rw [spaceGauge_pictureCoords h0 h2', (sq_solidPoint p).1, (sq_solidPoint p).2, e, e',
    mul_div_mul_left _ _ (inv_pos.2 hs).ne', ← Real.tan_eq_sin_div_cos,
    Real.arctan_tan hang.1 hang.2, sqRadius, mul_comm _ (p.1 ^ 2 + p.2.1 ^ 2),
    mul_div_cancel_right₀ _ (pow_ne_zero 2 (inv_pos.2 hs).ne')]
  rw [solidAngle, ← mul_assoc, div_mul_cancel₀ _ Real.two_pi_pos.ne',
    sinh_bandWidth_mul_bandHeight]

end BordismPresentation.ModularFunctor

end
