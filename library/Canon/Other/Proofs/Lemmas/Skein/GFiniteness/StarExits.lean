import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeotopy
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Squeeze
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.BallMotion

/-!
# The coordinates of a star made diagonal at an exit

Near a point of the bottom edge of the middle plane of the cube the coordinates of a star are
changed by a motion of a small ball so as to become diagonal with given scales in the coordinates
of the port there, the half space inside going to the side of the sphere.

## Main definitions

* `Canon.Skein.StarCube.exitPoint`, `Canon.Skein.StarCube.exitChart`,
  `Canon.Skein.StarCube.exitCoord`.

## Main statements

* `Canon.Skein.StarCube.eventually_exitMotion`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein.StarCube

/-- The point `(x, -1, 0)` of the bottom face. -/
def exitPoint (x : ℝ) : Space := !₂[x, -1, 0]

/-- The direction of the image of `(x, -1, 0)`. -/
def exitAngle (θ L x : ℝ) : ℝ := θ + Real.pi + 2 * Real.arctan (L * x)

/-- The speed along the radius at the image of `(x, -1, 0)`. -/
def exitScale (R L x : ℝ) : ℝ := R * L / (1 + (L * x) ^ 2)

/-- The point with coordinates `u` at the port in the direction `φ` of the sphere of radius `R`,
in units of `κ` along the radius and `2 * κ` across. -/
def exitChart (R κ φ : ℝ) (u : Space) : Space :=
  (R - κ * u 1) • radialVector φ + (2 * κ * u 0) • radialVector (φ + Real.pi / 2) +
    (2 * κ * u 2) • !₂[0, 0, 1]

/-- The coordinates of a point at that port. -/
def exitCoord (R κ φ : ℝ) (q : Space) : Space :=
  !₂[lateralCoord φ q / (2 * κ), (R - axialCoord φ q) / κ, q 2 / (2 * κ)]

variable {θ R L x φ κ : ℝ}

/-- The speed is positive. -/
lemma exitScale_pos (hR : 0 < R) (hL : 0 < L) (x : ℝ) : 0 < exitScale R L x :=
  div_pos (mul_pos hR hL) (by positivity)

/-- The coordinates of a star at an exit. -/
lemma starCoord_exitPoint (θ R L x : ℝ) :
    starCoord θ R L (exitPoint x) = R • radialVector (exitAngle θ L x) := by
  rw [starCoord_face θ R L (z := exitPoint x) (by simp [exitPoint]) (by simp [exitPoint])]
  simp [exitPoint, exitAngle]

/-- The port coordinates of a point given by them. -/
lemma coord_exitChart (R κ φ : ℝ) (u : Space) :
    axialCoord φ (exitChart R κ φ u) = R - κ * u 1 ∧
      lateralCoord φ (exitChart R κ φ u) = 2 * κ * u 0 ∧ exitChart R κ φ u 2 = 2 * κ * u 2 := by
  simp [exitChart, axialCoord_apply, lateralCoord_apply, radialVector, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  constructor
  · linear_combination (R - κ * u 1) * Real.sin_sq_add_cos_sq φ
  · linear_combination (2 * κ * u 0) * Real.sin_sq_add_cos_sq φ

/-- The coordinates of the point with given coordinates are those. -/
lemma exitCoord_exitChart (hκ : κ ≠ 0) (u : Space) :
    exitCoord R κ φ (exitChart R κ φ u) = u := by
  obtain ⟨hA, hL, hZ⟩ := coord_exitChart R κ φ u
  ext i
  fin_cases i <;> simp [exitCoord, hA, hL, hZ] <;> field_simp

/-- A point is the one with its coordinates. -/
lemma exitChart_exitCoord (hκ : κ ≠ 0) (q : Space) :
    exitChart R κ φ (exitCoord R κ φ q) = q := by
  conv_rhs => rw [coord_decomp φ q]
  simp [exitChart, exitCoord, mul_div_cancel₀, hκ]

/-- The linearisation of the coordinates of a star at an exit is the chart of its port. -/
lemma exitChart_eq (hφ : radialVector φ = radialVector (exitAngle θ L x)) (u : Space) :
    exitChart R (exitScale R L x) φ u =
      starCoord θ R L (exitPoint x) + fderiv ℝ (starCoord θ R L) (exitPoint x) u := by
  have hc := congrArg (fun p : Space => p 0) hφ
  have hs := congrArg (fun p : Space => p 1) hφ
  simp [radialVector] at hc hs
  have hperp : radialVector (φ + Real.pi / 2) =
      radialVector (exitAngle θ L x + Real.pi / 2) := by
    ext j
    fin_cases j <;> simp [radialVector, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hc, hs]
  rw [starCoord_exitPoint, exitChart, hφ, hperp]
  simp only [exitPoint, fderiv_starCoord_edge]
  simp [exitScale, exitAngle]
  module

/-- The coordinates of a star in the coordinates of the port at an exit. -/
def exitMap (θ R L x φ : ℝ) (u : Space) : Space :=
  exitCoord R (exitScale R L x) φ (starCoord θ R L (exitPoint x + u))

/-- In port coordinates the coordinates of a star are tangent to the identity, take the bottom
plane to the inside of the tangent plane, and the half space above
the bottom strictly inside. -/
lemma exitMap_spec (hR : 0 < R) (hL : 0 < L)
    (hφ : radialVector φ = radialVector (exitAngle θ L x)) :
    ContDiff ℝ ∞ (exitMap θ R L x φ) ∧ exitMap θ R L x φ 0 = 0 ∧
      HasFDerivAt (exitMap θ R L x φ) (ContinuousLinearMap.id ℝ Space) 0 ∧
      ∀ u, 0 ≤ u 1 → 0 ≤ exitMap θ R L x φ u 1 := by
  set κ := exitScale R L x
  have hκ := exitScale_pos hR hL x
  have hE : ContDiff ℝ ∞ (exitCoord R κ φ) := contDiff_piLp' 2 fun i => by
    fin_cases i <;> simp [exitCoord] <;> fun_prop
  have hf := contDiff_starCoord θ R L
  refine ⟨hE.comp (hf.comp (contDiff_const.add contDiff_id)), ?_, ?_, fun u hu => ?_⟩
  · have h := exitChart_eq (R := R) hφ (0 : Space)
    rw [map_zero, add_zero] at h
    rw [exitMap, add_zero, ← h, exitCoord_exitChart hκ.ne']
  · set D := fderiv ℝ (starCoord θ R L) (exitPoint x)
    set q₀ := starCoord θ R L (exitPoint x)
    set E := fderiv ℝ (exitCoord R κ φ) q₀
    have hEd : HasFDerivAt (exitCoord R κ φ) E (starCoord θ R L (exitPoint x + 0)) := by
      rw [add_zero]
      exact (hE.differentiable (by simp) q₀).hasFDerivAt
    have hfd : HasFDerivAt (fun u => starCoord θ R L (exitPoint x + u))
        (D.comp (ContinuousLinearMap.id ℝ Space)) 0 := by
      refine HasFDerivAt.comp (g := starCoord θ R L) (f := fun u : Space => exitPoint x + u) 0 ?_
        ((hasFDerivAt_id (0 : Space)).const_add _)
      simpa using (hf.differentiable (by simp) (exitPoint x)).hasFDerivAt
    have h1 : HasFDerivAt (exitMap θ R L x φ)
        (E.comp (D.comp (ContinuousLinearMap.id ℝ Space))) 0 :=
      hEd.comp 0 hfd
    have hE0 : HasFDerivAt (exitCoord R κ φ) E (q₀ + D 0) := by
      rw [map_zero, add_zero]
      exact (hE.differentiable (by simp) q₀).hasFDerivAt
    have h2 : HasFDerivAt (fun u => exitCoord R κ φ (q₀ + D u)) (E.comp D) 0 :=
      HasFDerivAt.comp (g := exitCoord R κ φ) (f := fun u : Space => q₀ + D u) 0 hE0
        (D.hasFDerivAt.const_add q₀)
    have h3 : E.comp D = ContinuousLinearMap.id ℝ Space :=
      h2.unique ((hasFDerivAt_id 0).congr_of_eventuallyEq (.of_forall fun u => by
        show exitCoord R κ φ (q₀ + D u) = u
        rw [← exitChart_eq hφ, exitCoord_exitChart hκ.ne']))
    exact h1.congr_fderiv (by rw [ContinuousLinearMap.comp_id, h3])
  · have hn : ‖starCoord θ R L (exitPoint x + u)‖ ≤ R := by
      rcases hu.eq_or_lt with h | h
      · exact (norm_starCoord_bottom θ hR.le (by simp [exitPoint, ← h])).le
      · exact (norm_starCoord_lt θ hR hL (by simp [exitPoint]; linarith)).le
    simp [exitMap, exitCoord]
    exact div_nonneg
      (by linarith [GraphModel.sq_coord_le φ (starCoord θ R L (exitPoint x + u))]) hκ.le

/-- For small radii a motion of the ball makes the coordinates of a star diagonal on the ball of
half the radius with given scales; elsewhere in the ball they are close to a diagonal map and
positive above the bottom plane. -/
theorem eventually_exitMotion (hR : 0 < R) (hL : 0 < L)
    (hφ : radialVector φ = radialVector (exitAngle θ L x)) {c : Fin 3 → ℝ}
    (hc : ∀ i, 0 < c i ∧ c i ≤ 1) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ K, IsBallMotion 0 r K ∧
      (∀ u, ‖u‖ ≤ r → ‖exitMap θ R L x φ u - u‖ ≤ τ * ‖u‖) ∧
      ∀ u ∈ closedBall (0 : Space) r,
        (‖u‖ ≤ r / 2 → exitMap θ R L x φ (K u) = !₂[c 0 * u 0, c 1 * u 1, c 2 * u 2]) ∧
        (∃ w : Space, (∀ i, ∃ g, c i ≤ g ∧ g ≤ 1 ∧ w i = g * u i) ∧
          ‖exitMap θ R L x φ (K u) - w‖ ≤ τ * ‖w‖) ∧
        (0 < u 1 → 0 < exitMap θ R L x φ (K u) 1) := by
  obtain ⟨η₀, hη₀, hcut⟩ :=
    LocalDiffeotopy.exists_bound_exists_small_displacement (W := Space)
  obtain ⟨hm, hm0, hmd, hm1⟩ := exitMap_spec hR hL hφ
  set F := exitMap θ R L x φ
  set N := 2 / min τ (1 / 2) with hNdef
  have hN0 : 0 < N := div_pos two_pos (lt_min hτ (by norm_num))
  have hNτ : 1 / N ≤ τ ∧ 1 / N ≤ 1 / 2 := by
    rw [hNdef, one_div_div]
    exact ⟨by linarith [min_le_left τ (1 / 2)], by linarith [min_le_right τ (1 / 2)]⟩
  set h : Space → Space := fun u => N • (F u - u) with hh
  have hhs : ContDiff ℝ ∞ h := (hm.sub contDiff_id).const_smul N
  have hh0 : h 0 = 0 := by simp [hh, hm0]
  have hhd : fderiv ℝ h 0 = 0 := by
    have : HasFDerivAt h
        (N • (ContinuousLinearMap.id ℝ Space - ContinuousLinearMap.id ℝ Space)) 0 :=
      (hmd.sub (hasFDerivAt_id 0)).const_smul N
    rw [this.fderiv, sub_self, smul_zero]
  have hsmall : ∀ᶠ u in 𝓝 (0 : Space), ‖fderiv ℝ h u‖ < η₀ :=
    ((hhs.continuous_fderiv (by simp)).norm.tendsto' 0 0 (by simp [hhd])).eventually_lt_const hη₀
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by linarith))]
    with r (hr : 0 < r) (hr' : r < ε / 4)
  have hb : ∀ R', R' ≤ 2 * r → ∀ u ∈ closedBall (0 : Space) (2 * R'), ‖fderiv ℝ h u‖ ≤ η₀ :=
    fun R' hR' u hu => (hball u (closedBall_subset_ball (by linarith) hu)).le
  obtain ⟨Y, hYs, hYd, hY0, hYc, hYe⟩ :=
    hcut (2 * r) (by linarith) h hhs.contDiffOn hh0 (hb _ le_rfl)
  obtain ⟨Z, hZs, hZd, hZ0, hZc, hZe⟩ :=
    hcut (r / 2) (by linarith) h hhs.contDiffOn hh0 (hb _ (by linarith))
  set A : Space → Space := fun u => N⁻¹ • Y u with hAdef
  set B : Space → Space := fun u => N⁻¹ • (Y u - Z u) with hBdef
  have hAs : ContDiff ℝ ∞ A := hYs.const_smul _
  have hBs : ContDiff ℝ ∞ B := (hYs.sub hZs).const_smul _
  have hd : ∀ {X : Space → Space}, ContDiff ℝ ∞ X → ∀ u, ‖fderiv ℝ (fun u => N⁻¹ • X u) u‖ ≤
      N⁻¹ * ‖fderiv ℝ X u‖ := fun hX u => by
    rw [fderiv_fun_const_smul ((hX.differentiable (by simp)) u), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hN0.le)]
  have hY12 : ∀ u, ‖fderiv ℝ Y u‖ ≤ 1 / 2 := fun u => by exact_mod_cast hYd u
  have hZ12 : ∀ u, ‖fderiv ℝ Z u‖ ≤ 1 / 2 := fun u => by exact_mod_cast hZd u
  have hA' : ∀ u, ‖fderiv ℝ A u‖ ≤ 1 / N := fun u => (hd hYs u).trans (by
    rw [one_div N]
    exact mul_le_of_le_one_right (inv_nonneg.2 hN0.le) ((hY12 u).trans (by norm_num)))
  have hB' : ∀ u, ‖fderiv ℝ B u‖ ≤ 1 / N := fun u => (hd (hYs.sub hZs) u).trans (by
    rw [one_div N]
    refine mul_le_of_le_one_right (inv_nonneg.2 hN0.le) ?_
    rw [fderiv_fun_sub ((hYs.differentiable (by simp)) u) ((hZs.differentiable (by simp)) u)]
    exact (norm_sub_le _ _).trans (by linarith [hY12 u, hZ12 u]))
  have hnn : ∀ {X : Space → Space}, (∀ u, ‖fderiv ℝ X u‖ ≤ 1 / N) →
      ∀ u, ‖fderiv ℝ X u‖₊ ≤ 1 / 2 := fun hX u => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    push_cast
    exact (hX u).trans hNτ.2
  obtain ⟨TA, UA, -, hUA, hUTA, hTUA, -, hA1, -⟩ := exists_displacement_isotopy hAs (hnn hA')
  obtain ⟨TB, UB, -, hUB, hUTB, hTUB, -, hB1, -⟩ := exists_displacement_isotopy hBs (hnn hB')
  have hlip : ∀ u v, ‖B u - B v‖ ≤ 1 / N * ‖u - v‖ := fun u v =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hBs.differentiable (by simp) z) (fun z _ => hB' z) (mem_univ v) (mem_univ u)
  have hF : ∀ u ∈ closedBall (0 : Space) (2 * r), u + A u = F u := fun u hu => by
    simp [hAdef, hYe u hu, hh, smul_smul, inv_mul_cancel₀ hN0.ne']
  set G : Space → Space := fun u => UA 1 (u + B u) with hG
  have hGs : ContDiff ℝ ∞ G :=
    (hUA.comp (contDiff_const.prodMk (contDiff_id.add hBs)))
  have hTA : ContDiff ℝ ∞ fun u => u + A u := contDiff_id.add hAs
  have hTB : ContDiff ℝ ∞ fun u => u + B u := contDiff_id.add hBs
  have hUA1 : ContDiff ℝ ∞ (UA 1) := hUA.comp (contDiff_const.prodMk contDiff_id)
  have hUB1 : ContDiff ℝ ∞ (UB 1) := hUB.comp (contDiff_const.prodMk contDiff_id)
  have hli : ∀ u, UB 1 (u + B u) = u := fun u => by rw [← hB1, hUTB]
  have hGball : IsBallMotion 0 r G := by
    refine ⟨hGs, Bijective.comp ⟨?_, ?_⟩ ⟨LeftInverse.injective hli, fun w => ⟨UB 1 w, by
      simp only [← hB1, hTUB]⟩⟩, fun u => ?_, fun u hu => ?_⟩
    · exact LeftInverse.injective (g := TA 1) (hTUA 1)
    · exact LeftInverse.surjective (g := TA 1) (hUTA 1)
    · have e1 : Injective (fderiv ℝ (fun u => u + B u) u) := by
        have h1 := fderiv_comp (g := UB 1) u ((hUB1.differentiable (by simp)) _)
          ((hTB.differentiable (by simp)) u)
        rw [show UB 1 ∘ (fun u => u + B u) = id from funext hli, fderiv_id] at h1
        exact LeftInverse.injective (g := fderiv ℝ (UB 1) (u + B u))
          fun v => (DFunLike.congr_fun h1 v).symm
      have e2 : ∀ w, Injective (fderiv ℝ (UA 1) w) := fun w => by
        have h1 := fderiv_comp (g := fun u => u + A u) w ((hTA.differentiable (by simp)) _)
          ((hUA1.differentiable (by simp)) w)
        rw [show (fun u => u + A u) ∘ UA 1 = id from funext fun z => by
          rw [comp_apply, ← hA1, hTUA]; rfl, fderiv_id] at h1
        exact LeftInverse.injective (g := fderiv ℝ (fun u => u + A u) (UA 1 w))
          fun v => (DFunLike.congr_fun h1 v).symm
      rw [hG, show (fun u => UA 1 (u + B u)) = UA 1 ∘ fun u => u + B u from rfl,
        fderiv_comp u ((hUA1.differentiable (by simp)) _) ((hTB.differentiable (by simp)) u)]
      exact (e2 _).comp e1
    · have : B u = A u := by
        simp [hBdef, hAdef, hZ0 u (by rwa [show 2 * (r / 2) = r by ring])]
      rw [hG]
      simp only
      rw [this, ← hA1, hUTA]
  have hFG : ∀ u ∈ closedBall (0 : Space) r, F (G u) = u + B u := fun u hu => by
    rw [← hF _ (closedBall_subset_closedBall (by linarith) ((hGball.mem_iff u).2 hu)), ← hA1,
      hG, hTUA]
  have hBF : ∀ u ∈ closedBall (0 : Space) r, ∃ b ∈ Icc (0 : ℝ) 1, B u = (1 - b) • (F u - u) :=
    fun u hu => by
      obtain ⟨b, hb, he⟩ := hZc u
      refine ⟨b, hb, ?_⟩
      rw [hBdef]
      simp only
      rw [he, hYe u (closedBall_subset_closedBall (by linarith) hu), hh]
      simp only [smul_smul, ← sub_smul]
      rw [show N⁻¹ * (N - b * N) = 1 - b by field_simp]
  have hB0 : B 0 = 0 := by
    obtain ⟨b, -, he⟩ := hBF 0 (mem_closedBall_self hr.le)
    rw [he, hm0, sub_zero, smul_zero]
  obtain ⟨hS, hSlin, hSfac⟩ := isBallMotion_shrink (c := c) hr hc
  refine ⟨G ∘ shrink c r, hGball.comp hS, fun u hu => ?_, fun u hu => ?_⟩
  · have hu' : u ∈ closedBall (0 : Space) (2 * r) := mem_closedBall_zero_iff.2 (by linarith)
    rw [← hF u hu', add_sub_cancel_left]
    have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ univ) => hAs.differentiable (by simp) z) (fun z _ => hA' z)
      (mem_univ (0 : Space)) (mem_univ u)
    have hA0 : A 0 = 0 := by
      simp [hAdef, hYe 0 (mem_closedBall_self (by linarith)), hh0]
    rw [hA0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hNτ.1 (norm_nonneg _))
  set w := shrink c r u with hw
  have hwB : w ∈ closedBall (0 : Space) r := (hS.mem_iff u).2 hu
  have hv : F (G w) = w + B w := hFG w hwB
  rw [comp_apply, ← hw, hv]
  refine ⟨fun hu2 => ?_, ⟨w, hSfac u, ?_⟩, fun hu1 => ?_⟩
  · rw [← hSlin u hu2, ← hw]
    obtain ⟨b, -, he⟩ := hZc w
    have hw2 : ‖w‖ ≤ r / 2 := by
      rw [hw, hSlin u hu2]
      refine le_trans ?_ hu2
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [norm_sq_eq, norm_sq_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_pow]
      have hi : ∀ i, c i ^ 2 * u i ^ 2 ≤ u i ^ 2 := fun i =>
        mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hc i).1.le (hc i).2)
      linarith [hi 0, hi 1, hi 2]
    have hmem : w ∈ closedBall (0 : Space) (r / 2) := mem_closedBall_zero_iff.2 hw2
    simp [hBdef, hZe w hmem,
      hYe w (closedBall_subset_closedBall (by linarith) hmem)]
  · have h1 := hlip w 0
    rw [hB0, sub_zero, sub_zero] at h1
    rw [add_sub_cancel_left]
    exact h1.trans (mul_le_mul_of_nonneg_right hNτ.1 (norm_nonneg _))
  · obtain ⟨g, hg, -, hgw⟩ := hSfac u 1
    have hw1 : 0 < w 1 := by rw [hw, hgw]; exact mul_pos ((hc 1).1.trans_le hg) hu1
    set w' : Space := !₂[w 0, 0, w 2] with hw'
    have hwn : ‖w - w'‖ = |w 1| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (w - w')), norm_sq_eq]
      simp [hw']
    have hw'B : w' ∈ closedBall (0 : Space) r := by
      rw [mem_closedBall_zero_iff] at hwB ⊢
      refine le_trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) hwB
      rw [norm_sq_eq, norm_sq_eq]
      simp [hw']
      positivity
    obtain ⟨b, hb, he⟩ := hBF w' hw'B
    have h0 : 0 ≤ B w' 1 := by
      rw [he]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      exact mul_nonneg (by linarith [hb.2]) (by simpa [hw'] using hm1 w' (by simp [hw']))
    have h1 : |B w 1 - B w' 1| ≤ 1 / 2 * |w 1| := by
      refine ((PiLp.norm_apply_le (p := 2) (B w - B w') 1).trans ?_)
      rw [← hwn]
      exact (hlip w w').trans (mul_le_mul_of_nonneg_right hNτ.2 (norm_nonneg _))
    rw [abs_of_pos hw1] at h1
    simp only [PiLp.add_apply]
    linarith [(abs_le.1 h1).1]

end Canon.Skein.StarCube
