import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DoubledBall.Arc
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsDomain
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Chart

/-!
# The round pants collared along the radii of the shell

The round pants with collars of the two small spheres that become radial in the shell: on the left
the radial collar carried by the cone over the left sphere seen in the shell and read back, on the
right its image under the half turn.

## Main definitions

* `Canon.PantsShell.domain`, `Canon.PantsShell.bordism`.

## Main results

* `Canon.PantsShell.toShell_collarMap_left`, `Canon.PantsShell.toShell_collarMap_right`
-/

noncomputable section

open Set Metric Module Function Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.PantsShell

open RoundPants (Boundary region leftCentre rightCentre)
open DoubledBall (halfTurn halfTurn_apply halfTurn_halfTurn)
open SphereCurves (sphere₂)

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### The cone over the left sphere seen in the shell -/

/-- The map homogeneous of degree one that takes a unit vector to the point of the shell over
that point of the left sphere. -/
def cone (v : E3) : E3 :=
  ((2 - √3) * ‖v‖ / (2 * ‖v‖ - v 0)) • !₂[2 * v 0 - ‖v‖, √3 * v 1, √3 * v 2]

/-- Its inverse. -/
def coneInv (w : E3) : E3 :=
  (‖w‖ / ((2 - √3) * (2 * ‖w‖ + w 0))) • !₂[2 * w 0 + ‖w‖, √3 * w 1, √3 * w 2]

theorem two_sub_sqrt_three_pos : (0 : ℝ) < 2 - √3 := by
  rw [sub_pos, Real.sqrt_lt] <;> norm_num

theorem two_sub_sqrt_three_lt : 2 - √3 < 268 / 1000 := by
  rw [sub_lt_comm, Real.lt_sqrt] <;> norm_num

private theorem cone_den_pos {v : E3} (hv : v ≠ 0) : 0 < 2 * ‖v‖ - v 0 := by
  have := norm_pos_iff.2 hv
  have := (le_abs_self _).trans (PiLp.norm_apply_le v 0)
  linarith

private theorem coneInv_den_pos {w : E3} (hw : w ≠ 0) : 0 < 2 * ‖w‖ + w 0 := by
  have := norm_pos_iff.2 hw
  have := (neg_le_abs _).trans (PiLp.norm_apply_le w 0)
  linarith

theorem norm_cone (v : E3) : ‖cone v‖ = (2 - √3) * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [cone]
  have hd := cone_den_pos hv
  have h : ‖(!₂[2 * v 0 - ‖v‖, √3 * v 1, √3 * v 2] : E3)‖ = 2 * ‖v‖ - v 0 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hd.le, norm_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (v 1 ^ 2 + v 2 ^ 2) * sqrt_three_sq - 3 * norm_sq v
  have := two_sub_sqrt_three_pos
  rw [cone, norm_smul, h, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_mul_cancel₀ _ hd.ne']

theorem coneInv_cone {v : E3} (hv : v ≠ 0) : coneInv (cone v) = v := by
  have hd := cone_den_pos hv
  have hn := norm_pos_iff.2 hv
  have hk := two_sub_sqrt_three_pos
  have hs := sqrt_three_sq
  have h0 : 2 * ‖cone v‖ + cone v 0 = 3 * (2 - √3) * ‖v‖ ^ 2 / (2 * ‖v‖ - v 0) := by
    rw [norm_cone]
    simp [cone]
    field_simp
    ring
  rw [coneInv, h0, norm_cone]
  ext i
  fin_cases i <;> simp [cone] <;> field_simp
  · ring
  · linear_combination v 1 * hs
  · linear_combination v 2 * hs

theorem cone_smul {a : ℝ} (ha : 0 < a) (v : E3) : cone (a • v) = a • cone v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [cone]
  have := cone_den_pos hv
  simp only [cone, norm_smul, Real.norm_eq_abs, abs_of_pos ha, PiLp.smul_apply, smul_eq_mul]
  rw [show 2 * (a * ‖v‖) - a * v 0 = a * (2 * ‖v‖ - v 0) by ring]
  ext i
  fin_cases i <;> simp <;> field_simp

/-- On unit vectors the cone is the left sphere seen in the shell. -/
theorem cone_eq_toShell {y : E3} (hy : ‖y‖ = 1) : cone y = toShell (leftCentre + y) := by
  have hd := cone_den_pos (v := y) (by intro e; simp [e] at hy)
  rw [hy, mul_one] at hd
  have hs := sqrt_three_sq
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have hN : ‖leftCentre + y - focus‖ ^ 2 = 2 * (2 + √3) * (2 - y 0) := by
    rw [norm_sq]
    simp [focus]
    linear_combination hs + (norm_sq y).symm.trans (by rw [hy, one_pow])
  rw [toShell, hN, cone, hy]
  ext i
  fin_cases i <;> simp [middle, flip_apply, focus] <;> field_simp
  · linear_combination (-2 * y 0) * hs
  · linear_combination (-y 1) * hs
  · linear_combination (-y 2) * hs

theorem contDiffAt_cone {v : E3} (hv : v ≠ 0) : ContDiffAt ℝ ∞ cone v := by
  have hn : ContDiffAt ℝ ∞ (fun w : E3 ↦ ‖w‖) v := contDiffAt_norm ℝ hv
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun w : E3 ↦ w i) v := fun i ↦
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt
  refine ((contDiffAt_const.mul hn).div ((contDiffAt_const.mul hn).sub (hc 0))
    (cone_den_pos hv).ne').smul (contDiffAt_euclidean.2 fun i ↦ ?_)
  fin_cases i <;> simp
  exacts [(contDiffAt_const.mul (hc 0)).sub hn, contDiffAt_const.mul (hc 1),
    contDiffAt_const.mul (hc 2)]

theorem contDiffAt_coneInv {w : E3} (hw : w ≠ 0) : ContDiffAt ℝ ∞ coneInv w := by
  have hn : ContDiffAt ℝ ∞ (fun u : E3 ↦ ‖u‖) w := contDiffAt_norm ℝ hw
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun u : E3 ↦ u i) w := fun i ↦
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt
  refine (hn.div (contDiffAt_const.mul ((contDiffAt_const.mul hn).add (hc 0)))
    (mul_pos two_sub_sqrt_three_pos (coneInv_den_pos hw)).ne').smul
      (contDiffAt_euclidean.2 fun i ↦ ?_)
  fin_cases i <;> simp
  exacts [(contDiffAt_const.mul (hc 0)).add hn, contDiffAt_const.mul (hc 1),
    contDiffAt_const.mul (hc 2)]

theorem cone_ne_zero {v : E3} (hv : v ≠ 0) : cone v ≠ 0 := by
  rw [← norm_pos_iff, norm_cone]
  exact mul_pos two_sub_sqrt_three_pos (norm_pos_iff.2 hv)

theorem bijective_fderiv_cone {v : E3} (hv : v ≠ 0) : Bijective (fderiv ℝ cone v) := by
  have he : coneInv ∘ cone =ᶠ[𝓝 v] id :=
    (isOpen_ne.eventually_mem hv).mono fun w hw ↦ coneInv_cone hw
  have e := (fderiv_comp v ((contDiffAt_coneInv (cone_ne_zero hv)).differentiableAt (by simp))
    ((contDiffAt_cone hv).differentiableAt (by simp))).symm.trans he.fderiv_eq
  rw [fderiv_id] at e
  have hi : Injective (fderiv ℝ cone v) := fun a b hab ↦
    (DFunLike.congr_fun e a).symm.trans
      ((congrArg (fderiv ℝ coneInv (cone v)) hab).trans (DFunLike.congr_fun e b))
  exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ cone v).toLinearMap) hi⟩

/-- The cone keeps the orientation. -/
theorem det_fderiv_cone_pos {v : E3} (hv : v ≠ 0) : 0 < (fderiv ℝ cone v).toLinearMap.det := by
  have hc : IsPreconnected ({0}ᶜ : Set E3) :=
    (isPathConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0).isConnected.isPreconnected
  set e : E3 := EuclideanSpace.single 0 1
  have h : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) cone v := by
    refine PreservesOrientationAt.of_isPreconnected (x := e) hc
      (fun q hq ↦ ((contDiffAt_cone hq).of_le (by simp)).contMDiffAt)
      (fun q hq ↦ by rw [Skein.Closure.differential_eq_fderiv]; exact bijective_fderiv_cone hq)
      (by simp [e]) ?_ hv
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    have hn : HasFDerivAt (fun w : E3 ↦ ‖w‖) (innerSL ℝ e) e := by
      have := ((hasFDerivAt_id (𝕜 := ℝ) e).norm_sq).sqrt (by simp [e])
      refine (this.congr_of_eventuallyEq (.of_forall fun w ↦ ?_)).congr_fderiv ?_
      · simp [Real.sqrt_sq]
      · ext w; simp [e]
    have hp : ∀ i : Fin 3, HasFDerivAt (fun w : E3 ↦ w i)
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) e := fun i ↦
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
    have hden : 2 * ‖e‖ - e 0 ≠ 0 := by simp [e]; norm_num
    have hu : HasFDerivAt (fun w : E3 ↦ (!₂[2 * w 0 - ‖w‖, √3 * w 1, √3 * w 2] : E3))
        (((2 : ℝ) • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) - innerSL ℝ e).smulRight
            (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
          (√3 • (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ)).smulRight
            (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
          (√3 • (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ)).smulRight
            (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) e :=
      (((((hp 0).const_mul 2).sub hn).smul_const _).add (((hp 1).const_mul √3).smul_const _)
        |>.add (((hp 2).const_mul √3).smul_const _)).congr_of_eventuallyEq
          (.of_forall fun w ↦ by ext i; fin_cases i <;> simp)
    have hs := ((hn.const_mul (2 - √3)).mul
      ((hasDerivAt_inv hden).comp_hasFDerivAt e ((hn.const_mul 2).sub (hp 0)))).smul hu
    have hd : HasFDerivAt cone _ e :=
      hs.congr_of_eventuallyEq (.of_forall fun w ↦ by simp [cone, div_eq_mul_inv])
    rw [Skein.Closure.differential_eq_fderiv, hd.fderiv,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    have hk := two_sub_sqrt_three_pos
    have h2 : ((2 : ℝ) - 1)⁻¹ = 1 := by norm_num
    simp [LinearMap.toMatrix_apply, e, h2]
    have : (0 : ℝ) < √3 := by positivity
    norm_num
    positivity
  have h' := (preservesOrientation_self_iff_det_pos _ _).1 h
  rwa [Skein.Closure.differential_eq_fderiv] at h'

/-! ### The two charts -/

/-- Where the charts are used. -/
def chartSource : Set E3 := {v | v ≠ 0 ∧ ‖v‖ < 2}

/-- The cone read back in space. -/
def leftChart (v : E3) : E3 := ofShell (cone v)

/-- The image of the left chart under the half turn. -/
def rightChart (v : E3) : E3 := halfTurn (leftChart (halfTurn v))

theorem isOpen_chartSource : IsOpen chartSource :=
  isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)

theorem toShell_leftChart (v : E3) : toShell (leftChart v) = cone v := toShell_ofShell _

theorem norm_halfTurn (v : E3) : ‖halfTurn v‖ = ‖v‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, halfTurn_apply]

theorem halfTurn_ne_zero {v : E3} (hv : v ≠ 0) : halfTurn v ≠ 0 := by
  rwa [← norm_ne_zero_iff, norm_halfTurn, norm_ne_zero_iff]

theorem halfTurn_mem_chartSource {v : E3} (hv : v ∈ chartSource) : halfTurn v ∈ chartSource :=
  ⟨halfTurn_ne_zero hv.1, (norm_halfTurn v).trans_lt hv.2⟩

theorem toShell_focus : toShell focus = -middle := by
  simp [toShell]

theorem cone_ne_neg_middle {v : E3} (hv : ‖v‖ < 2) : cone v ≠ -middle := fun e ↦ by
  have h := congrArg norm e
  rw [norm_cone, norm_neg, show ‖middle‖ = 1 by
    simp [middle, EuclideanSpace.norm_eq, Fin.sum_univ_three]] at h
  nlinarith [two_sub_sqrt_three_pos, two_sub_sqrt_three_lt, norm_nonneg v]

theorem contDiffAt_leftChart {v : E3} (hv : v ∈ chartSource) : ContDiffAt ℝ ∞ leftChart v :=
  (contDiffAt_ofShell (cone_ne_neg_middle hv.2)).comp v (contDiffAt_cone hv.1)

theorem contDiffAt_rightChart {v : E3} (hv : v ∈ chartSource) : ContDiffAt ℝ ∞ rightChart v :=
  halfTurn.contDiff.contDiffAt.comp v
    ((contDiffAt_leftChart (halfTurn_mem_chartSource hv)).comp v halfTurn.contDiff.contDiffAt)

/-- Reading back keeps the orientation. -/
theorem det_fderiv_ofShell_pos {w : E3} (hw : w ≠ -middle) :
    0 < (fderiv ℝ ofShell w).toLinearMap.det := by
  have hp : ofShell w ≠ focus := fun e ↦ hw <| by rw [← toShell_ofShell w, e, toShell_focus]
  have h : 0 < (fderiv ℝ toShell (ofShell w)).toLinearMap.det := by
    have := (preservesOrientation_self_iff_det_pos _ _).1 (preservesOrientationAt_toShell hp)
    rwa [Skein.Closure.differential_eq_fderiv] at this
  have e := fderiv_comp w ((contDiffAt_toShell hp).differentiableAt (by simp))
    ((contDiffAt_ofShell hw).differentiableAt (by simp))
  rw [show toShell ∘ ofShell = id from funext toShell_ofShell, fderiv_id] at e
  have := congrArg (fun f : E3 →L[ℝ] E3 ↦ f.toLinearMap.det) e
  simp at this
  by_contra hle
  nlinarith

theorem det_fderiv_leftChart_pos {v : E3} (hv : v ∈ chartSource) :
    0 < (fderiv ℝ leftChart v).toLinearMap.det := by
  rw [show leftChart = ofShell ∘ cone from rfl, fderiv_comp v
    ((contDiffAt_ofShell (cone_ne_neg_middle hv.2)).differentiableAt (by simp))
    ((contDiffAt_cone hv.1).differentiableAt (by simp))]
  simpa using mul_pos (det_fderiv_ofShell_pos (cone_ne_neg_middle hv.2)) (det_fderiv_cone_pos hv.1)

theorem det_fderiv_rightChart_pos {v : E3} (hv : v ∈ chartSource) :
    0 < (fderiv ℝ rightChart v).toLinearMap.det := by
  have hl := ((contDiffAt_leftChart (halfTurn_mem_chartSource hv)).differentiableAt
    (by simp)).hasFDerivAt
  have h : HasFDerivAt rightChart _ v :=
    halfTurn.hasFDerivAt.comp v (hl.comp v halfTurn.hasFDerivAt)
  rw [h.fderiv]
  have hh : halfTurn.toLinearMap.det * halfTurn.toLinearMap.det = 1 := by
    rw [← map_mul, show halfTurn.toLinearMap * halfTurn.toLinearMap = 1 from
      LinearMap.ext halfTurn_halfTurn, map_one]
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  rw [mul_left_comm, hh, mul_one]
  exact det_fderiv_leftChart_pos (halfTurn_mem_chartSource hv)

/-- A map of space with positive Jacobian about a point is a local diffeomorphism there that keeps
the orientation. -/
private theorem of_det_pos {f : E3 → E3} (hf : ∀ v ∈ chartSource, ContDiffAt ℝ ∞ f v)
    (hd : ∀ v ∈ chartSource, 0 < (fderiv ℝ f v).toLinearMap.det) {v : E3} (hv : v ∈ chartSource) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f v ∧
      PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) f v := by
  refine ⟨isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_chartSource
    (fun w hw ↦ (hf w hw).contMDiffAt.contMDiffWithinAt) hv ?_, ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact (LinearMap.equivOfDetNeZero _ (hd v hv).ne').bijective
  · refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [Skein.Closure.differential_eq_fderiv]
    exact hd v hv

theorem injOn_leftChart : InjOn leftChart {0}ᶜ := fun v hv w hw h ↦ by
  rw [← coneInv_cone hv, ← toShell_leftChart, h, toShell_leftChart, coneInv_cone hw]

theorem injOn_rightChart : InjOn rightChart {0}ᶜ := fun v hv w hw h ↦ by
  rw [← halfTurn_halfTurn v, ← halfTurn_halfTurn w]
  refine congrArg _ (injOn_leftChart (halfTurn_ne_zero hv) (halfTurn_ne_zero hw) ?_)
  rw [← halfTurn_halfTurn (leftChart _), ← halfTurn_halfTurn (leftChart (halfTurn w))]
  exact congrArg _ h

/-- Where the left chart sends a short vector. -/
theorem leftChart_estimates {v : E3} (hv : v ≠ 0) (h : ‖v‖ < 26 / 25) :
    (1 ≤ ‖leftChart v - leftCentre‖ ↔ 1 ≤ ‖v‖) ∧ leftChart v 0 < 0 ∧
      ‖leftChart v‖ < 7 / 2 := by
  set p := leftChart v with hp
  have hne : p ≠ focus := fun e ↦ cone_ne_neg_middle (v := v) (by linarith) <| by
    rw [← toShell_leftChart, ← hp, e, toShell_focus]
  have hT := norm_toShell_sq hne
  rw [hp, toShell_leftChart, norm_cone, ← hp] at hT
  have hs := sqrt_three_sq
  have h3 : (0 : ℝ) < √3 := by positivity
  have hk := two_sub_sqrt_three_pos
  have hk' := two_sub_sqrt_three_lt
  have hn := norm_pos_iff.2 hv
  have hfp : 0 < ‖p - focus‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne)
    positivity
  have hN : ‖p - focus‖ ^ 2 = ‖p‖ ^ 2 - 2 * √3 * p 0 + 3 := by
    rw [norm_sq, norm_sq]; simp [focus]; linear_combination hs
  have hN' : ‖p + focus‖ ^ 2 = ‖p‖ ^ 2 + 2 * √3 * p 0 + 3 := by
    rw [norm_sq, norm_sq]; simp [focus]; linear_combination hs
  have hL : ‖p - leftCentre‖ ^ 2 = ‖p‖ ^ 2 + 4 * p 0 + 4 := by
    rw [RoundPants.norm_sq_sub_leftCentre, norm_sq]; ring
  set c := ((2 - √3) * ‖v‖) ^ 2 with hc
  have hc1 : c < 79 / 1000 := by
    have : (2 - √3) * ‖v‖ < 268 / 1000 * (26 / 25) :=
      mul_lt_mul'' hk' h hk.le hn.le
    have h0 : 0 ≤ (2 - √3) * ‖v‖ := by positivity
    refine (pow_lt_pow_left₀ this h0 two_ne_zero).trans ?_
    norm_num
  have hc0 : 0 < c := by positivity
  have key : (‖v‖ ^ 2 - 1) * ((2 - √3) ^ 2 * ‖p - focus‖ ^ 2) =
      2 * √3 * (2 - √3) * (‖p - leftCentre‖ ^ 2 - 1) := by
    rw [hL, hN]
    rw [hN, hN', hc] at hT
    linear_combination hT + (‖p‖ ^ 2 + 3 + 2 * √3 * p 0) * hs
  have hrel : (1 - c) * (‖p‖ ^ 2 + 3) = -(2 * √3 * (1 + c)) * p 0 := by
    rw [hN, hN'] at hT
    linear_combination -hT
  refine ⟨?_, ?_, ?_⟩
  · have ha : 0 < (2 - √3) ^ 2 * ‖p - focus‖ ^ 2 := by positivity
    have hb : 0 < 2 * √3 * (2 - √3) := by positivity
    rw [← one_le_sq_iff₀ (norm_nonneg _), ← one_le_sq_iff₀ hn.le, ← sub_nonneg,
      ← mul_nonneg_iff_of_pos_left hb, ← key, mul_nonneg_iff_of_pos_right ha, sub_nonneg]
  · have h1 : 0 < (1 - c) * (‖p‖ ^ 2 + 3) := mul_pos (by linarith) (by positivity)
    by_contra hle
    have h2 : 0 ≤ 2 * √3 * (1 + c) * p 0 := mul_nonneg (by positivity) (not_lt.1 hle)
    linarith
  · have habs : -(p 0) ≤ ‖p‖ := (neg_le_abs _).trans (PiLp.norm_apply_le p 0)
    have h32 : √3 < 1733 / 1000 := by rw [Real.sqrt_lt] <;> norm_num
    have hm : 0 ≤ ‖p‖ := norm_nonneg p
    by_contra hge
    push Not at hge
    have h1 : -(2 * √3 * (1 + c)) * p 0 ≤ 2 * (1733 / 1000) * (1079 / 1000) * ‖p‖ := by
      calc -(2 * √3 * (1 + c)) * p 0 = 2 * √3 * (1 + c) * -(p 0) := by ring
        _ ≤ 2 * √3 * (1 + c) * ‖p‖ := mul_le_mul_of_nonneg_left habs (by positivity)
        _ ≤ 2 * (1733 / 1000) * (1079 / 1000) * ‖p‖ := by gcongr; linarith
    have h2 : 921 / 1000 * (‖p‖ ^ 2 + 3) ≤ (1 - c) * (‖p‖ ^ 2 + 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith only [h1, h2, hrel, hge, sq_nonneg (‖p‖ - 7 / 2)]

/-! ### The domain -/

/-- The collars: radial in the shell at the two small spheres, radial in space at the large
one. -/
def collarMap (p : Boundary × ℝ) : E3 :=
  Sum.elim (Sum.elim (fun y ↦ leftChart (RadialCollar.collarMap 0 (1 / 4) 1 (y, p.2)))
    fun y ↦ rightChart (RadialCollar.collarMap 0 (1 / 4) 1 (y, p.2)))
    (fun y ↦ RadialCollar.collarMap 0 (-1) 4 (y, p.2)) p.1

theorem small_ne_zero (p : UnitSphere 2 × ℝ) :
    RadialCollar.collarMap 0 (1 / 4) 1 p ≠ 0 := by
  simpa using RadialCollar.collarMap_sub_ne_zero (c := 0) (σ := 1 / 4) one_pos p

theorem norm_small_lt (p : UnitSphere 2 × ℝ) :
    ‖RadialCollar.collarMap 0 (1 / 4) 1 p‖ < 26 / 25 := by
  simpa using RoundPants.norm_small_lt (c := 0) p

theorem small_mem_chartSource (p : UnitSphere 2 × ℝ) :
    RadialCollar.collarMap 0 (1 / 4) 1 p ∈ chartSource :=
  ⟨small_ne_zero p, (norm_small_lt p).trans (by norm_num)⟩

theorem rightChart_apply_zero_pos (p : UnitSphere 2 × ℝ) :
    0 < rightChart (RadialCollar.collarMap 0 (1 / 4) 1 p) 0 := by
  rw [show rightChart (RadialCollar.collarMap 0 (1 / 4) 1 p) 0 =
    -(leftChart (halfTurn (RadialCollar.collarMap 0 (1 / 4) 1 p)) 0) by
      simp [rightChart, halfTurn_apply]]
  have := (leftChart_estimates (halfTurn_ne_zero (small_ne_zero p))
    ((norm_halfTurn _).trans_lt (norm_small_lt p))).2.1
  linarith

theorem norm_leftChart_small_lt (p : UnitSphere 2 × ℝ) :
    ‖leftChart (RadialCollar.collarMap 0 (1 / 4) 1 p)‖ < 7 / 2 :=
  (leftChart_estimates (small_ne_zero p) (norm_small_lt p)).2.2

theorem norm_rightChart_small_lt (p : UnitSphere 2 × ℝ) :
    ‖rightChart (RadialCollar.collarMap 0 (1 / 4) 1 p)‖ < 7 / 2 := by
  rw [rightChart, norm_halfTurn]
  exact (leftChart_estimates (halfTurn_ne_zero (small_ne_zero p))
    ((norm_halfTurn _).trans_lt (norm_small_lt p))).2.2

theorem lt_norm_large (p : UnitSphere 2 × ℝ) :
    7 / 2 < ‖RadialCollar.collarMap 0 (-1) 4 p‖ := by
  rw [← sub_zero (RadialCollar.collarMap 0 (-1) 4 p),
    RadialCollar.norm_collarMap_sub (by norm_num)]
  have h := RadialCollar.lt_radius (σ := -1) (a := 4) (by norm_num) (by norm_num) p.2
  have := Real.add_one_le_exp (-1 / 8 : ℝ)
  linarith

theorem injective_collarMap : Injective collarMap := by
  have hs := RadialCollar.injective_collarMap (c := 0) (σ := 1 / 4) one_pos (by norm_num)
  have ho := RadialCollar.injective_collarMap (c := 0) (σ := -1) (a := 4) (by norm_num)
    (by norm_num)
  have hlr : ∀ p q, leftChart (RadialCollar.collarMap 0 (1 / 4) 1 p) ≠
      rightChart (RadialCollar.collarMap 0 (1 / 4) 1 q) := fun p q e ↦ by
    have h1 := (leftChart_estimates (small_ne_zero p) (norm_small_lt p)).2.1
    rw [e] at h1
    linarith [rightChart_apply_zero_pos q]
  rintro ⟨(x | x) | x, s⟩ ⟨(y | y) | y, t⟩ h <;>
    simp only [collarMap, Sum.elim_inl, Sum.elim_inr] at h
  · simpa using hs (injOn_leftChart (small_ne_zero _) (small_ne_zero _) h)
  · exact absurd h (hlr _ _)
  · exact absurd (congrArg norm h)
      ((norm_leftChart_small_lt _).trans (lt_norm_large _)).ne
  · exact absurd h.symm (hlr _ _)
  · simpa using hs (injOn_rightChart (small_ne_zero _) (small_ne_zero _) h)
  · exact absurd (congrArg norm h)
      ((norm_rightChart_small_lt _).trans (lt_norm_large _)).ne
  · exact absurd (congrArg norm h.symm)
      ((norm_leftChart_small_lt _).trans (lt_norm_large _)).ne
  · exact absurd (congrArg norm h.symm)
      ((norm_rightChart_small_lt _).trans (lt_norm_large _)).ne
  · simpa using ho h

theorem isLocalDiffeomorph_collarMap :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ collarMap := by
  have hid : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
  have hs := RadialCollar.isLocalDiffeomorph_collarMap (c := 0) (σ := 1 / 4) one_pos (by norm_num)
  rintro ⟨(y | y) | y, s⟩
  · exact (((isLocalDiffeomorph_inl (M' := UnitSphere 2) y).comp _ _
      (isLocalDiffeomorph_inl (M' := UnitSphere 2) (Sum.inl y))).prodMap (hid s)).of_comp_right
      (f := Prod.map (Sum.inl ∘ Sum.inl) id) (h := collarMap)
      ((hs (y, s)).comp _ _ (of_det_pos (fun _ ↦ contDiffAt_leftChart)
        (fun _ ↦ det_fderiv_leftChart_pos) (small_mem_chartSource (y, s))).1)
  · exact (((isLocalDiffeomorph_inr (M' := UnitSphere 2) y).comp _ _
      (isLocalDiffeomorph_inl (M' := UnitSphere 2) (Sum.inr y))).prodMap (hid s)).of_comp_right
      (f := Prod.map (Sum.inl ∘ Sum.inr) id) (h := collarMap)
      ((hs (y, s)).comp _ _ (of_det_pos (fun _ ↦ contDiffAt_rightChart)
        (fun _ ↦ det_fderiv_rightChart_pos) (small_mem_chartSource (y, s))).1)
  · exact ((isLocalDiffeomorph_inr (M' := UnitSphere 2 ⊕ UnitSphere 2) y).prodMap
      (hid s)).of_comp_right (f := Prod.map Sum.inr id) (h := collarMap)
      (RadialCollar.isLocalDiffeomorph_collarMap (by norm_num) (by norm_num) (y, s))

private theorem one_lt_norm_sub_rightCentre {p : E3} (h : p 0 < 0) :
    1 < ‖p - rightCentre‖ := by
  have := RoundPants.norm_sq_sub_rightCentre p
  nlinarith [norm_nonneg (p - rightCentre), sq_nonneg (p 1), sq_nonneg (p 2)]

private theorem halfTurn_sub_centres (p : E3) :
    ‖halfTurn p - leftCentre‖ = ‖p - rightCentre‖ ∧
      ‖halfTurn p - rightCentre‖ = ‖p - leftCentre‖ := by
  constructor <;>
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), RoundPants.norm_sq_sub_leftCentre,
      RoundPants.norm_sq_sub_rightCentre]
    simp [halfTurn_apply]
    ring

theorem collarMap_mem_region_iff (p : Boundary × ℝ) : collarMap p ∈ region ↔ 0 ≤ p.2 := by
  obtain ⟨(y | y) | y, s⟩ := p
  all_goals simp only [collarMap, Sum.elim_inl, Sum.elim_inr]
  rotate_right
  · rw [RoundPants.mem_region]
    have h := RadialCollar.radius_le_iff (σ := -1) (a := 4) (s := s) (by norm_num) (by norm_num)
    rw [← RadialCollar.norm_collarMap_sub (c := 0) (by norm_num) (y, s), sub_zero] at h
    rw [h]
    have hp := lt_norm_large (y, s)
    have h1 := norm_le_insert' (RadialCollar.collarMap 0 (-1) 4 (y, s)) leftCentre
    have h2 := norm_le_insert' (RadialCollar.collarMap 0 (-1) 4 (y, s)) rightCentre
    refine ⟨fun e ↦ e.1, fun e ↦ ⟨e, ?_, ?_⟩⟩ <;>
      linarith [RoundPants.norm_leftCentre, RoundPants.norm_rightCentre]
  all_goals
    rw [RoundPants.mem_region]
    have h := RadialCollar.le_radius_iff (σ := 1 / 4) (s := s) one_pos (by norm_num)
    rw [← RadialCollar.norm_collarMap_sub (c := 0) one_pos (y, s), sub_zero] at h
    rw [← h]
    set v := RadialCollar.collarMap 0 (1 / 4) 1 (y, s)
  · obtain ⟨hiff, h0, hn⟩ := leftChart_estimates (small_ne_zero (y, s)) (norm_small_lt (y, s))
    exact ⟨fun e ↦ hiff.1 e.2.1,
      fun e ↦ ⟨hn.le.trans (by norm_num), hiff.2 e, (one_lt_norm_sub_rightCentre h0).le⟩⟩
  · obtain ⟨hiff, h0, hn⟩ := leftChart_estimates (halfTurn_ne_zero (small_ne_zero (y, s)))
      ((norm_halfTurn _).trans_lt (norm_small_lt (y, s)))
    rw [norm_halfTurn] at hiff
    simp only [rightChart, norm_halfTurn, (halfTurn_sub_centres _).1, (halfTurn_sub_centres _).2]
    exact ⟨fun e ↦ hiff.1 e.2.2,
      fun e ↦ ⟨hn.le.trans (by norm_num), (one_lt_norm_sub_rightCentre h0).le, hiff.2 e⟩⟩

theorem halfTurn_leftCentre_add (y : E3) :
    halfTurn (leftCentre + halfTurn y) = rightCentre + y := by
  ext i; fin_cases i <;> simp [halfTurn_apply] <;> ring

/-- The faces are those of the round pants. -/
theorem collarMap_zero (x : Boundary) : collarMap (x, 0) = RoundPants.collarMap (x, 0) := by
  obtain (y | y) | y := x <;>
    simp only [collarMap, RoundPants.collarMap, Sum.elim_inl, Sum.elim_inr,
      RadialCollar.collarMap_zero, one_smul, zero_add]
  · rw [leftChart, cone_eq_toShell (norm_eq_of_mem_sphere y), ofShell_toShell]
  · rw [rightChart, leftChart,
      cone_eq_toShell ((norm_halfTurn _).trans (norm_eq_of_mem_sphere y)), ofShell_toShell,
      halfTurn_leftCentre_add]

/-- The round pants with these collars. -/
def domain : CollaredDomain 2 Boundary where
  carrier := region
  collarMap := collarMap
  isCompact_carrier := RoundPants.domain.isCompact_carrier
  injective_collarMap := injective_collarMap
  isLocalDiffeomorph_collarMap := isLocalDiffeomorph_collarMap
  mem_carrier_iff := collarMap_mem_region_iff
  isOpen_diff := by
    have h : collarMap '' {p | p.2 = 0} = RoundPants.domain.collarMap '' {p | p.2 = 0} :=
      image_congr fun p (hp : p.2 = 0) ↦ by
        obtain ⟨x, t⟩ := p
        obtain rfl : t = 0 := hp
        exact collarMap_zero x
    rw [h]
    exact RoundPants.domain.isOpen_diff

/-- The collar of the incoming spheres. -/
def inCollar (p : (UnitSphere 2 ⊕ UnitSphere 2) × EuclideanHalfSpace 1) : domain.Space :=
  domain.collar (Sum.inl p.1, p.2)

/-- The collar of the outgoing sphere. -/
def outCollar (p : UnitSphere 2 × EuclideanHalfSpace 1) : domain.Space :=
  domain.collar (Sum.inr p.1, p.2)

theorem val_outCollar (p : UnitSphere 2 × EuclideanHalfSpace 1) :
    domain.val (outCollar p) = RadialCollar.halfCollar 0 (-1) 4 p := rfl

theorem isOpenEmbedding_inCollar : Topology.IsOpenEmbedding inCollar :=
  domain.isOpenEmbedding_collar.comp
    (Topology.IsOpenEmbedding.inl.prodMap Topology.IsOpenEmbedding.id)

theorem isOpenEmbedding_outCollar : Topology.IsOpenEmbedding outCollar :=
  domain.isOpenEmbedding_collar.comp
    (Topology.IsOpenEmbedding.inr.prodMap Topology.IsOpenEmbedding.id)

theorem isLocalDiffeomorph_inCollar :
    IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ inCollar := fun p ↦
  ((isLocalDiffeomorph_inl (M' := UnitSphere 2) p.1).prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.2)).comp _ _
    (domain.isLocalDiffeomorph_collar _)

theorem isLocalDiffeomorph_outCollar :
    IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ outCollar := fun p ↦
  ((isLocalDiffeomorph_inr (M' := UnitSphere 2 ⊕ UnitSphere 2) p.1).prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.2)).comp _ _
    (domain.isLocalDiffeomorph_collar _)

/-- A collar that is a chart after a radial collar keeps the orientation. -/
private theorem preservesOrientationAt_smallCollar {f : E3 → E3}
    (hf : ∀ v ∈ chartSource, ContDiffAt ℝ ∞ f v)
    (hd : ∀ v ∈ chartSource, 0 < (fderiv ℝ f v).toLinearMap.det)
    {g : UnitSphere 2 × EuclideanHalfSpace 1 → domain.Space}
    (hg : ∀ p, domain.val (g p) = f (RadialCollar.halfCollar 0 (1 / 4) 1 p))
    (hgd : MDifferentiable (collarModel 2) (collarModel 2) g)
    (p : UnitSphere 2 × EuclideanHalfSpace 1) :
    PreservesOrientationAt
      ((ManifoldOrientation.sphere 2).prod (ManifoldOrientation.halfSpace 1)) domain.orientation
      g p := by
  have h := RadialCollar.preservesOrientationAt_halfCollar (c := 0) (σ := 1 / 4) one_pos
    (by norm_num) p
  rw [if_pos (by norm_num)] at h
  have hmem : RadialCollar.halfCollar 0 (1 / 4) 1 p ∈ chartSource := small_mem_chartSource _
  have hk : MDifferentiableAt (collarModel 2) (𝓡 3) (RadialCollar.halfCollar 0 (1 / 4) 1) p :=
    ((RadialCollar.isLocalDiffeomorph_collarMap one_pos (by norm_num) _).mdifferentiableAt
      (by simp)).comp p (mdifferentiableAt_id.prodMap
        ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero))
  have h' := PreservesOrientationAt.comp (g := f) (of_det_pos hf hd hmem).2 h
    (((hf _ hmem).differentiableAt (by simp)).mdifferentiableAt) hk
  rw [show f ∘ RadialCollar.halfCollar 0 (1 / 4) 1 = domain.val ∘ g from
    (funext hg).symm] at h'
  exact PreservesOrientationAt.of_comp_left (g := domain.val) (o'' := standardOrientation 3)
    (domain.isOrientationPreserving_val _) h' ((domain.contMDiff_val _).mdifferentiableAt (by simp))
    (hgd p)

theorem mdifferentiable_inCollar : MDifferentiable (collarModel 2) (collarModel 2) inCollar :=
  isLocalDiffeomorph_inCollar.mdifferentiable (by simp)

theorem isOrientationPreserving_inCollar :
    IsOrientationPreserving (sphere₂.disjointUnion sphere₂).collarOrientation domain.orientation
      inCollar := by
  set o := ManifoldOrientation.sphere 2
  rintro ⟨y | y, s⟩
  · exact PreservesOrientationAt.of_comp_right (f := Prod.map Sum.inl id) (g := inCollar)
      (x := (y, s))
      ((o.isOrientationPreserving_inl o).prodMap (isOrientationPreserving_id _)
        (fun z ↦ mdifferentiableAt_inl z) mdifferentiable_id (y, s))
      (preservesOrientationAt_smallCollar (fun _ ↦ contDiffAt_leftChart)
        (fun _ ↦ det_fderiv_leftChart_pos) (fun _ ↦ rfl)
        (mdifferentiable_inCollar.comp fun q ↦
          (mdifferentiableAt_inl q.1).prodMap mdifferentiableAt_id) (y, s))
      (mdifferentiable_inCollar _) ((mdifferentiableAt_inl y).prodMap mdifferentiableAt_id)
  · exact PreservesOrientationAt.of_comp_right (f := Prod.map Sum.inr id) (g := inCollar)
      (x := (y, s))
      ((o.isOrientationPreserving_inr o).prodMap (isOrientationPreserving_id _)
        (fun z ↦ mdifferentiableAt_inr z) mdifferentiable_id (y, s))
      (preservesOrientationAt_smallCollar (fun _ ↦ contDiffAt_rightChart)
        (fun _ ↦ det_fderiv_rightChart_pos) (fun _ ↦ rfl)
        (mdifferentiable_inCollar.comp fun q ↦
          (mdifferentiableAt_inr q.1).prodMap mdifferentiableAt_id) (y, s))
      (mdifferentiable_inCollar _) ((mdifferentiableAt_inr y).prodMap mdifferentiableAt_id)

theorem isOrientationReversing_outCollar :
    IsOrientationReversing sphere₂.collarOrientation domain.orientation outCollar := fun p ↦ by
  have h := RadialCollar.preservesOrientationAt_halfCollar (c := 0) (σ := -1) (a := 4)
    (by norm_num) (by norm_num) p
  rw [if_neg (by norm_num), ← funext val_outCollar] at h
  exact PreservesOrientationAt.of_comp_left (g := domain.val) (o'' := -standardOrientation 3)
    (isOrientationPreserving_neg_neg_iff.2 domain.isOrientationPreserving_val _) h
    ((domain.contMDiff_val _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_outCollar p).mdifferentiableAt (by simp))

/-- The round pants from two spheres to one, collared for the shell. -/
@[reducible]
def bordism : Bordism (sphere₂.disjointUnion sphere₂) sphere₂ where
  carrier := domain.Space
  orientation := domain.orientation
  inCollar := inCollar
  outCollar := outCollar
  isOpenEmbedding_inCollar := isOpenEmbedding_inCollar
  isOpenEmbedding_outCollar := isOpenEmbedding_outCollar
  isLocalDiffeomorph_inCollar := isLocalDiffeomorph_inCollar
  isLocalDiffeomorph_outCollar := isLocalDiffeomorph_outCollar
  isOrientationPreserving_inCollar := isOrientationPreserving_inCollar
  isOrientationReversing_outCollar := isOrientationReversing_outCollar
  disjoint_collars := disjoint_left.2 fun z ⟨_, hp⟩ ⟨_, hq⟩ ↦ by
    cases congrArg Prod.fst (domain.isOpenEmbedding_collar.injective (hp.trans hq.symm))
  boundary_eq := by
    rw [domain.boundary_eq]
    ext z
    constructor
    · rintro ⟨⟨y | y, s⟩, hs, rfl⟩
      · exact Or.inl ⟨(y, s), hs, rfl⟩
      · exact Or.inr ⟨(y, s), hs, rfl⟩
    · rintro (⟨⟨y, s⟩, hs, rfl⟩ | ⟨⟨y, s⟩, hs, rfl⟩)
      · exact ⟨(Sum.inl y, s), hs, rfl⟩
      · exact ⟨(Sum.inr y, s), hs, rfl⟩

/-- The half turn in the shell: an inversion in the unit sphere and a mirror. -/
theorem toShell_halfTurn {p : E3} (h : p ≠ focus) (h' : p + focus ≠ 0) :
    toShell (halfTurn p) =
      (‖toShell p‖ ^ 2)⁻¹ • !₂[toShell p 0, -(toShell p 1), toShell p 2] := by
  have hn : ‖p - focus‖ ^ 2 ≠ 0 := by simpa [sub_eq_zero] using h
  have hn' : ‖p + focus‖ ^ 2 ≠ 0 := by simpa using h'
  have hq : ‖halfTurn p - focus‖ ^ 2 = ‖p + focus‖ ^ 2 := by
    rw [norm_sq, norm_sq]; simp [focus, halfTurn_apply]; ring
  have hd : ‖p + focus‖ ^ 2 = ‖p - focus‖ ^ 2 + 4 * √3 * p 0 := by
    rw [norm_sq, norm_sq]; simp [focus]; ring
  rw [eq_div_iff hn |>.2 (norm_toShell_sq h), inv_div, toShell, hq, toShell]
  set N := ‖p - focus‖ ^ 2
  set N' := ‖p + focus‖ ^ 2
  ext i
  fin_cases i <;> simp [middle, flip_apply, focus, halfTurn_apply] <;> field_simp
  linear_combination (-1 : ℝ) * hd

/-- The left collar in the shell. -/
theorem toShell_collarMap_left (y : UnitSphere 2) (s : ℝ) :
    toShell (collarMap (Sum.inl (Sum.inl y), s)) =
      RadialCollar.radius (1 / 4) 1 s • toShell (leftCentre + (y : E3)) := by
  simp only [collarMap, Sum.elim_inl, RadialCollar.collarMap, zero_add]
  rw [toShell_leftChart, cone_smul (RadialCollar.radius_pos one_pos s),
    cone_eq_toShell (norm_eq_of_mem_sphere y)]

/-- The right collar in the shell. -/
theorem toShell_collarMap_right (y : UnitSphere 2) (s : ℝ) :
    toShell (collarMap (Sum.inl (Sum.inr y), s)) =
      RadialCollar.radius (-1 / 4) 1 s • toShell (rightCentre + (y : E3)) := by
  set a := RadialCollar.radius (1 / 4) 1 s with ha'
  have ha : 0 < a := RadialCollar.radius_pos one_pos s
  have hh : ‖halfTurn (y : E3)‖ = 1 := (norm_halfTurn _).trans (norm_eq_of_mem_sphere y)
  have hq : ∀ v : E3, v ≠ 0 → ‖v‖ < 2 →
      toShell (halfTurn (leftChart v)) =
        (((2 - √3) * ‖v‖) ^ 2)⁻¹ • !₂[cone v 0, -(cone v 1), cone v 2] := fun v hv hv' ↦ by
    have h1 : leftChart v ≠ focus := fun e ↦ cone_ne_neg_middle hv' <| by
      rw [← toShell_leftChart, e, toShell_focus]
    have h2 : leftChart v + focus ≠ 0 := fun e ↦ by
      have := norm_toShell_sq h1
      rw [e, norm_zero, zero_pow two_ne_zero, toShell_leftChart, mul_eq_zero] at this
      simp [cone_ne_zero hv, sub_eq_zero, h1] at this
    rw [toShell_halfTurn h1 h2, toShell_leftChart, norm_cone]
  have hlt : a < 2 := by
    have := RoundPants.exp_thirtySecond_lt
    have := RadialCollar.radius_lt (σ := 1 / 4) one_pos (by norm_num) s
    rw [ha']
    linarith
  simp only [collarMap, Sum.elim_inl, Sum.elim_inr, RadialCollar.collarMap, zero_add, rightChart]
  rw [map_smul, ← ha', ← halfTurn_leftCentre_add, ← ofShell_toShell (leftCentre + halfTurn _),
    ← cone_eq_toShell hh, ← leftChart,
    hq _ (smul_ne_zero ha.ne' (halfTurn_ne_zero (ne_zero_of_mem_unit_sphere y)))
      (by rwa [norm_smul, hh, mul_one, Real.norm_eq_abs, abs_of_pos ha]),
    hq _ (halfTurn_ne_zero (ne_zero_of_mem_unit_sphere y)) (by rw [hh]; norm_num),
    cone_smul ha, norm_smul, hh, Real.norm_eq_abs, abs_of_pos ha,
    show RadialCollar.radius (-1 / 4) 1 s = a⁻¹ by
      simp [ha', RadialCollar.radius, ← Real.exp_neg]; ring]
  ext i
  fin_cases i <;> simp <;> field_simp

end Canon.PantsShell

end
