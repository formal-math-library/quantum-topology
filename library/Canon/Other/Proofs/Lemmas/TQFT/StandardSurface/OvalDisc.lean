import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.UprightOval
import Canon.Other.Proofs.TQFT.BHMV.ConformalBlocks

/-!
# Meridian discs of upright ovals

The part of the handlebody in the plane of an upright oval is a disc, but the normal lines of the
collar at the oval may lean out of that plane. Bent along those lines near the oval it becomes a
meridian disc: the abscissa is moved by the drift of the normal line through the planar point, cut
off away from the oval, so that the disc stays a graph over the plane.

## Main definitions

* `Canon.StandardSurface.UprightOval.fill`: the disc filling the oval in its plane.
* `Canon.StandardSurface.UprightOval.normalPlane`: the planar parts of the normal lines.

## Main results

* `Canon.StandardSurface.UprightOval.exists_isMeridianDisc`
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction
open Skein.Closure (cn sn)

/-- The coordinates of an upright plane. -/
abbrev UprightPlane : Type := EuclideanSpace ℝ (Fin 2)

/-- The point of space over a point of the upright plane at an abscissa. -/
def overPlane (x : ℝ) (y : UprightPlane) : Space := !₂[x, y 0, y 1]

lemma abs_apply_le_norm (v : UprightPlane) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v i

lemma norm_sq_plane (v : UprightPlane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma norm_circlePoint (t : ℝ) : ‖(!₂[cn t, sn t] : UprightPlane)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_plane]
  simpa [add_comm] using Skein.Closure.sn_sq_add_cn_sq t

/-- Polar coordinates by the turning parameter. -/
lemma exists_smul_circlePoint {v : UprightPlane} (hv : v ≠ 0) :
    ∃ t, v = ‖v‖ • (!₂[cn t, sn t] : UprightPlane) := by
  have hn := norm_ne_zero_iff.2 hv
  obtain ⟨t, hs, hc⟩ := Skein.Closure.exists_sn_cn (S := v 1 / ‖v‖) (C := v 0 / ‖v‖) (by
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hn), norm_sq_plane,
      add_comm])
  refine ⟨t, ?_⟩
  rw [hs, hc]
  ext i
  fin_cases i <;> simp [field]

variable {g : ℕ}

namespace UprightOval

variable (σ : UprightOval g)

/-- The unit disc laid into the plane of the oval, its circle along the oval. -/
def fill (v : UprightPlane) : UprightPlane := !₂[σ.ordinate (v 0), v 1 * σ.stretch (v 0)]

/-- The planar part of the normal lines at the oval: the point of radius `1 - w` is on the line at
the parameter of its direction, at the time `w`. -/
def normalPlane (v : UprightPlane) : UprightPlane :=
  !₂[σ.ordinate (v 0 / ‖v‖) + (1 - ‖v‖) * σ.push 1 (v 0 / ‖v‖),
    v 1 / ‖v‖ * σ.stretch (v 0 / ‖v‖) * (1 - 2 * (1 - ‖v‖))]

/-- The drift of the normal lines out of the plane of the oval, in the same coordinates. -/
def drift (v : UprightPlane) : ℝ := (1 - ‖v‖) * σ.push 0 (v 0 / ‖v‖)

lemma overPlane_normalPlane {r : ℝ} (hr : 0 < r) (t u : ℝ) :
    overPlane (σ.abscissa + (1 - u) * σ.drift (r • !₂[cn t, sn t]))
      (σ.normalPlane (r • !₂[cn t, sn t])) = σ.pushed u (1 - r) t := by
  have hn : ‖r • (!₂[cn t, sn t] : UprightPlane)‖ = r := by
    rw [norm_smul, norm_circlePoint, mul_one, Real.norm_of_nonneg hr.le]
  ext i
  fin_cases i <;> simp [overPlane, normalPlane, drift, pushed, hn, hr.ne', mul_assoc]

lemma overPlane_normalPlane_abscissa {r : ℝ} (hr : 0 < r) (t : ℝ) :
    overPlane σ.abscissa (σ.normalPlane (r • !₂[cn t, sn t])) = σ.pushed 1 (1 - r) t := by
  simpa using σ.overPlane_normalPlane hr t 1

lemma normalPlane_of_norm_eq_one {v : UprightPlane} (hv : ‖v‖ = 1) :
    σ.normalPlane v = σ.fill v := by
  simp [normalPlane, fill, hv]

lemma mem_Icc_of_norm_le {v : UprightPlane} (hv : ‖v‖ ≤ 1) : v 0 ∈ Icc (-1 : ℝ) 1 :=
  mem_Icc.2 (abs_le.1 ((abs_apply_le_norm v 0).trans hv))

lemma rounded_fill {v : UprightPlane} (hv : ‖v‖ ≤ 1) :
    rounded g (overPlane σ.abscissa (σ.fill v)) = (1 - ‖v‖ ^ 2) * σ.stretch (v 0) ^ 2 := by
  rw [rounded, profile_congr (q' := σ.base (v 0)) (by simp [overPlane, base])
    (by simp [overPlane, fill, base]), UprightOval.base,
    σ.profile_eq _ (mem_Icc_of_norm_le hv), norm_sq_plane]
  simp [overPlane, fill]
  ring

lemma injOn_fill : InjOn σ.fill (closedBall 0 1) := by
  intro v hv w hw e
  rw [mem_closedBall_zero_iff] at hv hw
  have h0 := congrArg (· 0) e
  have h1 := congrArg (· 1) e
  simp [fill] at h0 h1
  have e0 := σ.strictMonoOn_ordinate.injOn (mem_Icc_of_norm_le hv) (mem_Icc_of_norm_le hw) h0
  rw [e0] at h1
  ext i
  fin_cases i
  · exact e0
  · exact mul_right_cancel₀ (σ.stretch_pos _ (mem_Icc_of_norm_le hw)).ne' h1

lemma contDiffAt_fill {v : UprightPlane} (hv : ‖v‖ ≤ 1) : ContDiffAt ℝ ∞ σ.fill v := by
  have hc : ∀ i : Fin 2, ContDiffAt ℝ ∞ (fun v : UprightPlane => v i) v := fun i =>
    (EuclideanSpace.proj i : UprightPlane →L[ℝ] ℝ).contDiff.contDiffAt
  refine contDiffAt_piLp _ |>.2 fun i => ?_
  fin_cases i
  · simpa [fill, Function.comp_def] using σ.contDiff_ordinate.contDiffAt.comp v (hc 0)
  · simpa [fill, Function.comp_def] using
      (hc 1).mul ((σ.contDiffAt_stretch _ (mem_Icc_of_norm_le hv)).comp v (hc 0))

lemma injective_fderiv_fill {v : UprightPlane} (hv : ‖v‖ ≤ 1) : Injective (fderiv ℝ σ.fill v) := by
  have ha := mem_Icc_of_norm_le hv
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hd := ((σ.contDiffAt_fill hv).differentiableAt (by simp)).hasFDerivAt
  have hc : ∀ i : Fin 2, HasFDerivAt (fun v : UprightPlane => v i)
      (EuclideanSpace.proj i : UprightPlane →L[ℝ] ℝ) v :=
    fun i => (EuclideanSpace.proj i : UprightPlane →L[ℝ] ℝ).hasFDerivAt
  have hp := fun i : Fin 2 => (EuclideanSpace.proj i : UprightPlane →L[ℝ] ℝ).hasFDerivAt.comp v hd
  have e0 := ((hp 0).congr_of_eventuallyEq
    (f₁ := fun v : UprightPlane => σ.ordinate (v 0)) (.of_forall fun x => by simp [fill])).unique
    ((σ.contDiff_ordinate.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt v (hc 0))
  have e1 := ((hp 1).congr_of_eventuallyEq
    (f₁ := fun v : UprightPlane => v 1 * σ.stretch (v 0))
      (.of_forall fun x => by simp [fill])).unique
    ((hc 1).mul (((σ.contDiffAt_stretch _ ha).differentiableAt
      (by simp)).hasDerivAt.comp_hasFDerivAt v (hc 0)))
  have h0 := DFunLike.congr_fun e0 w
  have h1 := DFunLike.congr_fun e1 w
  simp [hw, (σ.deriv_ordinate_pos _ ha).ne'] at h0 h1
  ext i
  fin_cases i
  · simpa using h0
  · simp [h0, (σ.stretch_pos _ ha).ne'] at h1
    simpa using h1

lemma contDiffAt_normalPlane {v : UprightPlane} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ σ.normalPlane v ∧ ContDiffAt ℝ ∞ σ.drift v := by
  have hn : ContDiffAt ℝ ∞ (fun v : UprightPlane => ‖v‖) v := contDiffAt_norm ℝ hv
  have hc : ∀ i : Fin 2, ContDiffAt ℝ ∞ (fun v : UprightPlane => v i / ‖v‖) v := fun i =>
    ((EuclideanSpace.proj i : UprightPlane →L[ℝ] ℝ).contDiff.contDiffAt).div hn
      (norm_ne_zero_iff.2 hv)
  have hm : v 0 / ‖v‖ ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_div, abs_norm, div_le_one (norm_pos_iff.2 hv)]
    exact abs_apply_le_norm v 0
  have hw : ContDiffAt ℝ ∞ (fun v : UprightPlane => 1 - ‖v‖) v := contDiffAt_const.sub hn
  have hp : ∀ i, ContDiffAt ℝ ∞ (fun v : UprightPlane => σ.push i (v 0 / ‖v‖)) v := fun i =>
    ((σ.contDiff_push i).contDiffAt.comp v (hc 0) :)
  refine ⟨contDiffAt_piLp _ |>.2 fun i => ?_, hw.mul (hp 0)⟩
  fin_cases i
  · simpa [normalPlane] using
      ((σ.contDiff_ordinate.contDiffAt.comp v (hc 0) :)).add (hw.mul (hp 1))
  · simpa [normalPlane, Function.comp_def] using
      ((hc 1).mul ((σ.contDiffAt_stretch _ hm).comp v (hc 0))).mul
        (contDiffAt_const.sub (contDiffAt_const.mul hw))

/-- Along the circle the planar normal lines are transverse to the oval and leave the region it
bounds. -/
lemma fderiv_normalPlane_circle (t : ℝ) :
    Bijective (fderiv ℝ σ.normalPlane !₂[cn t, sn t]) ∧
      fderiv ℝ (fun v => rounded g (overPlane σ.abscissa (σ.normalPlane v))) !₂[cn t, sn t]
        !₂[cn t, sn t] < 0 := by
  set v : UprightPlane := !₂[cn t, sn t] with hv
  have hv1 : ‖v‖ = 1 := norm_circlePoint t
  have hv0 : v ≠ 0 := by rw [← norm_ne_zero_iff, hv1]; norm_num
  have hK := ((σ.contDiffAt_normalPlane hv0).1.differentiableAt (by simp)).hasFDerivAt
  set L := fderiv ℝ σ.normalPlane v
  set S := σ.stretch (cn t)
  set p := σ.push 1 (cn t)
  -- the radial derivative
  have hr : HasDerivAt (fun r : ℝ => r • v) v 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
  have hK1 : HasFDerivAt σ.normalPlane L ((1 : ℝ) • v) := by rwa [one_smul]
  have hline : (fun r => σ.normalPlane (r • v)) =ᶠ[𝓝 (1 : ℝ)] fun r =>
      !₂[σ.ordinate (cn t) + (1 - r) * p, sn t * S * (1 - 2 * (1 - r))] := by
    filter_upwards [eventually_gt_nhds zero_lt_one] with r hr
    have hn : ‖r • v‖ = r := by rw [norm_smul, hv1, mul_one, Real.norm_of_nonneg hr.le]
    ext i
    rw [hv] at hn
    fin_cases i <;> simp [normalPlane, hn, hv, hr.ne', S, p]
  have eL : ∀ i : Fin 2, L v i = ![-p, 2 * (sn t * S)] i := fun i => by
    have h := (EuclideanSpace.proj i : UprightPlane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
      (hK1.comp_hasDerivAt (1 : ℝ) hr)
    refine HasDerivAt.unique (f := fun r => σ.normalPlane (r • v) i)
      (by simpa [Function.comp_def] using h) ?_
    refine HasDerivAt.congr_of_eventuallyEq ?_ (hline.fun_comp fun y : UprightPlane => y i)
    simp only [Function.comp_def]
    have hl : HasDerivAt (fun r : ℝ => 1 - r) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_sub 1
    fin_cases i
    · simpa using (hl.mul_const p).const_add (σ.ordinate (cn t))
    · simpa [mul_comm, mul_left_comm] using ((hl.const_mul 2).const_sub 1).const_mul (sn t * S)
  -- the derivative along the oval
  set w : UprightPlane := !₂[-(2 * Real.pi * sn t), 2 * Real.pi * cn t] with hw
  have hc : HasDerivAt (fun u => (!₂[cn u, sn u] : UprightPlane)) w t := by
    have h := ((Skein.Closure.hasDerivAt_cn t).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add ((Skein.Closure.hasDerivAt_sn t).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    refine (h.congr_of_eventuallyEq (.of_forall fun u => ?_)).congr_deriv ?_
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp [hw]
  have hq := (σ.contDiff_ordinate.differentiable (by simp) (cn t)).hasDerivAt.comp t
    (Skein.Closure.hasDerivAt_cn t)
  have hS := ((σ.contDiffAt_stretch _ (cn_mem t)).differentiableAt (by simp)).hasDerivAt.comp t
    (Skein.Closure.hasDerivAt_cn t)
  have hKt : HasDerivAt (fun u => σ.normalPlane !₂[cn u, sn u]) (L w) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun u => (!₂[cn u, sn u] : UprightPlane)) t hK hc
  have eW : ∀ i : Fin 2, L w i = ![deriv σ.ordinate (cn t) * -(2 * Real.pi * sn t),
      2 * Real.pi * cn t * S + sn t * (deriv σ.stretch (cn t) * -(2 * Real.pi * sn t))] i :=
    fun i => by
    have h := (EuclideanSpace.proj i : UprightPlane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hKt
    refine HasDerivAt.unique (f := fun u => σ.normalPlane !₂[cn u, sn u] i)
      (by simpa [Function.comp_def] using h) ?_
    have e : (fun u => σ.normalPlane !₂[cn u, sn u] i) = fun u =>
        ![σ.ordinate (cn u), sn u * σ.stretch (cn u)] i := funext fun u => by
      fin_cases i <;> simp [normalPlane, norm_circlePoint]
    rw [e]
    fin_cases i
    · simpa [Function.comp_def] using hq
    · simpa [Function.comp_def] using (Skein.Closure.hasDerivAt_sn t).fun_mul hS
  have hsq := Skein.Closure.sn_sq_add_cn_sq t
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨α, β, rfl⟩ : ∃ α β : ℝ, x = α • v + β • w := by
      refine ⟨cn t * x 0 + sn t * x 1, (cn t * x 1 - sn t * x 0) / (2 * Real.pi), ?_⟩
      ext i
      fin_cases i <;> simp [hv, hw] <;> field_simp
      · linear_combination -(x 0) * hsq
      · linear_combination -(x 1) * hsq
    have h0 := congrArg (· 0) hx
    have h1 := congrArg (· 1) hx
    simp [map_add, map_smul, eL, eW] at h0 h1
    have hd := σ.pushMinor_zero_pos t
    have hα : α * σ.pushMinor 0 t = 0 := by
      simp only [pushMinor]
      linear_combination (cn t * S - sn t ^ 2 * deriv σ.stretch (cn t)) * h0 +
        sn t * deriv σ.ordinate (cn t) * h1
    have hβ : 2 * Real.pi * β * σ.pushMinor 0 t = 0 := by
      simp only [pushMinor]
      linear_combination -2 * sn t * S * h0 - p * h1
    simp [hd.ne'] at hα hβ
    simp [hα, hβ]
  refine ⟨⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩, ?_⟩
  -- the profile falls along the radius
  have hh : DifferentiableAt ℝ (fun v => rounded g (overPlane σ.abscissa (σ.normalPlane v))) v := by
    refine ((contDiff_rounded g).differentiable (by simp) _).comp v ?_
    refine ContDiffAt.differentiableAt (n := ∞) (contDiffAt_piLp _ |>.2 fun i => ?_) (by simp)
    have hk := fun j : Fin 2 =>
      (EuclideanSpace.proj j : UprightPlane →L[ℝ] ℝ).contDiff.contDiffAt.comp v
      (σ.contDiffAt_normalPlane hv0).1
    fin_cases i
    · simpa [overPlane] using contDiffAt_const
    · simpa [overPlane, Function.comp_def] using hk 0
    · simpa [overPlane, Function.comp_def] using hk 1
  have hh1 : HasFDerivAt (fun v => rounded g (overPlane σ.abscissa (σ.normalPlane v)))
      (fderiv ℝ (fun v => rounded g (overPlane σ.abscissa (σ.normalPlane v))) v)
      ((1 : ℝ) • v) := by
    rw [one_smul]; exact hh.hasFDerivAt
  have hpu : HasDerivAt (fun r => σ.pushed 1 (1 - r) t)
      ((-p) • EuclideanSpace.single 1 1 + (2 * (sn t * S)) • EuclideanSpace.single 2 1) 1 := by
    have hl : HasDerivAt (fun r : ℝ => 1 - r) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_sub 1
    have h := (((hl.mul_const p).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).add
      ((((hl.const_mul 2).const_sub 1).const_mul (sn t * S)).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).const_add
      (!₂[σ.abscissa, σ.ordinate (cn t), 0] : Space)
    refine (h.congr_of_eventuallyEq (.of_forall fun r => ?_)).congr_deriv ?_
    · ext i; fin_cases i <;> simp [pushed, S, p]
    · ext i; fin_cases i <;> simp; ring
  have hd := ((contDiff_rounded g).differentiable (by simp) (σ.pushed 1 (1 - 1) t)).hasFDerivAt
  have h := (hh1.comp_hasDerivAt (1 : ℝ) hr).unique
    ((hd.comp_hasDerivAt (f := fun r => σ.pushed 1 (1 - r) t) (1 : ℝ) hpu).congr_of_eventuallyEq (by
      filter_upwards [eventually_gt_nhds zero_lt_one] with r hr
      simp [hv, σ.overPlane_normalPlane_abscissa hr]))
  rw [h, sub_self, σ.pushed_zero, map_add, map_smul, map_smul,
    show fderiv ℝ (rounded g) (σ.point t) (EuclideanSpace.single 1 1) =
      StandardCollar.gradient g (σ.point t) 1 from rfl,
    show fderiv ℝ (rounded g) (σ.point t) (EuclideanSpace.single 2 1) =
      StandardCollar.gradient g (σ.point t) 2 from rfl, gradient_point]
  simp
  rcases σ.push_one_or_height_ne_zero t with h | h
  · nlinarith [mul_self_pos.2 h, sq_nonneg (sn t * S)]
  · nlinarith [mul_self_pos.2 h, sq_nonneg p]

/-- An annulus about the circle on which the planar normal lines are a chart of the plane, outside
the region of the oval beyond the circle. -/
lemma exists_normalChart :
    ∃ δ > 0, δ < 1 ∧ InjOn σ.normalPlane {v | |1 - ‖v‖| < δ} ∧
      (∀ v : UprightPlane, |1 - ‖v‖| < δ → Bijective (fderiv ℝ σ.normalPlane v)) ∧
      ∀ v : UprightPlane, |1 - ‖v‖| < δ → 1 ≤ ‖v‖ →
        rounded g (overPlane σ.abscissa (σ.normalPlane v)) ≤ 0 := by
  set h : UprightPlane → ℝ := fun v => rounded g (overPlane σ.abscissa (σ.normalPlane v))
  have hU : IsOpen {v : UprightPlane | v ≠ 0} := isOpen_compl_singleton
  have hK : ContDiffOn ℝ ∞ σ.normalPlane {v | v ≠ 0} := fun v hv =>
    (σ.contDiffAt_normalPlane hv).1.contDiffWithinAt
  have hh : ContDiffOn ℝ ∞ h {v | v ≠ 0} := fun v hv => by
    refine (ContDiffAt.comp v (contDiff_rounded g).contDiffAt
      (contDiffAt_piLp _ |>.2 fun i => ?_)).contDiffWithinAt
    have hk := fun j : Fin 2 =>
      (EuclideanSpace.proj j : UprightPlane →L[ℝ] ℝ).contDiff.contDiffAt.comp v
      (σ.contDiffAt_normalPlane hv).1
    fin_cases i
    · simpa [overPlane] using contDiffAt_const
    · simpa [overPlane, Function.comp_def] using hk 0
    · simpa [overPlane, Function.comp_def] using hk 1
  have hne : ∀ v ∈ sphere (0 : UprightPlane) 1, v ≠ 0 := fun v hv =>
    ne_zero_of_mem_unit_sphere ⟨v, hv⟩
  set N : Set UprightPlane := {v | v ≠ 0} ∩ fderiv ℝ σ.normalPlane ⁻¹'
    Set.range fun e : UprightPlane ≃L[ℝ] UprightPlane => (e : UprightPlane →L[ℝ] UprightPlane)
  set N' : Set UprightPlane := {v | v ≠ 0} ∩ (fun v => fderiv ℝ h v v) ⁻¹' Iio 0
  have hN : IsOpen N := (hK.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
    ContinuousLinearEquiv.isOpen
  have hN' : IsOpen N' := ((hh.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
    continuousOn_id).isOpen_inter_preimage hU isOpen_Iio
  have hsub : sphere (0 : UprightPlane) 1 ⊆ N ∩ N' := fun v hv => by
    have h0 := hne v hv
    obtain ⟨t, ht⟩ := exists_smul_circlePoint h0
    rw [mem_sphere_zero_iff_norm] at hv
    rw [hv, one_smul] at ht
    obtain ⟨hb, hn⟩ := σ.fderiv_normalPlane_circle t
    refine ⟨⟨h0, (LinearEquiv.ofBijective (fderiv ℝ σ.normalPlane v).toLinearMap
      (ht ▸ hb)).toContinuousLinearEquiv, ?_⟩, h0, ?_⟩
    · ext1 x; rfl
    · rw [ht]; exact hn
  obtain ⟨W, hW, hSW, hinj⟩ := InjOn.exists_isOpen_superset (f := σ.normalPlane)
    (fun v hv w hw e => σ.injOn_fill (sphere_subset_closedBall hv) (sphere_subset_closedBall hw) <|
      by
      rwa [σ.normalPlane_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hv),
        σ.normalPlane_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hw)] at e)
    (isCompact_sphere _ _) (fun v hv => (σ.contDiffAt_normalPlane (hne v hv)).1.continuousAt)
    fun v hv => by
      obtain ⟨-, e, he⟩ := (hsub hv).1
      have hv' := (σ.contDiffAt_normalPlane (hne v hv)).1
      let P := hv'.toOpenPartialHomeomorph σ.normalPlane
        (he ▸ (hv'.differentiableAt (by simp)).hasFDerivAt) (by simp)
      exact ⟨P.source, P.open_source.mem_nhds
        (ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _), P.injOn⟩
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_sphere (0 : UprightPlane) 1).exists_cthickening_subset_open
    (hW.inter (hN.inter hN')) (subset_inter hSW hsub)
  have hmem : ∀ v : UprightPlane, |1 - ‖v‖| < min δ (1 / 2) → v ∈ W ∩ (N ∩ N') := fun v hv => by
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hv
    have hn : 0 < ‖v‖ := by linarith [(abs_lt.1 h2).2]
    refine hδsub (mem_cthickening_of_dist_le v (‖v‖⁻¹ • v) δ _ ?_ ?_)
    · simp [norm_smul, hn.ne']
    · rw [dist_eq_norm, show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, ← abs_of_pos hn, ← abs_mul, abs_of_pos hn, sub_mul, one_mul,
        inv_mul_cancel₀ hn.ne', abs_sub_comm]
      exact h1.le
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun v hv w hw => hinj (hmem v hv).1 (hmem w hw).1, fun v hv => ?_, fun v hv hv1 => ?_⟩
  · obtain ⟨-, e, he⟩ := (hmem v hv).2.1
    rw [← he]
    exact e.bijective
  set u : UprightPlane := ‖v‖⁻¹ • v
  have hn : 0 < ‖v‖ := by linarith
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hn.ne']
  have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, hu]; norm_num
  have hd : ∀ r ∈ Icc 1 ‖v‖, HasDerivAt (fun r => h (r • u)) (fderiv ℝ h (r • u) u) r ∧
      fderiv ℝ h (r • u) u < 0 := fun r hr => by
    have hr0 : 0 < r := by linarith [hr.1]
    have hru : r • u ≠ 0 := smul_ne_zero hr0.ne' hu0
    refine ⟨HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => r • u) r
      ((hh.contDiffAt (hU.mem_nhds hru)).differentiableAt (by simp)).hasFDerivAt
      (by simpa using (hasDerivAt_id r).smul_const u), ?_⟩
    have := (hmem (r • u) (by
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr0.le, abs_sub_comm,
        abs_of_nonneg (by linarith [hr.1])]
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hv
      linarith [hr.2])).2.2.2
    simp only [mem_preimage, mem_Iio, map_smul, smul_eq_mul] at this
    exact neg_of_mul_neg_right this hr0.le
  have hanti : AntitoneOn (fun r => h (r • u)) (Icc 1 ‖v‖) :=
    (strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun r hr => (hd r hr).1.continuousAt.continuousWithinAt)
      fun r hr => by
        rw [(hd r (interior_subset hr)).1.deriv]; exact (hd r (interior_subset hr)).2).antitoneOn
  have := hanti ⟨le_rfl, hv1⟩ ⟨hv1, le_rfl⟩ hv1
  obtain ⟨t, ht⟩ := exists_smul_circlePoint hu0
  simp only [one_smul] at this
  show h v ≤ 0
  rw [show h v = h (‖v‖ • u) by rw [smul_inv_smul₀ hn.ne']]
  refine this.trans (le_of_eq ?_)
  show rounded g (overPlane σ.abscissa (σ.normalPlane u)) = 0
  rw [ht, hu, σ.overPlane_normalPlane_abscissa one_pos, sub_self, pushed_zero, rounded_point]

/-- The abscissa of the meridian disc over a point of the plane: over the planar normal lines near
the oval that of the normal line, elsewhere that of the oval. -/
def bend (δ : ℝ) (y : UprightPlane) : ℝ :=
  σ.abscissa + (σ.normalPlane '' {v | |1 - ‖v‖| < δ}).indicator
    ((fun v => Real.smoothTransition (2 - (2 / δ) ^ 2 * (1 - ‖v‖) ^ 2) * σ.drift v) ∘
      invFunOn σ.normalPlane {v | |1 - ‖v‖| < δ}) y

lemma bend_normalPlane {δ : ℝ} (hinj : InjOn σ.normalPlane {v | |1 - ‖v‖| < δ}) {v : UprightPlane}
    (hv : |1 - ‖v‖| < δ) :
    σ.bend δ (σ.normalPlane v) = σ.abscissa +
      Real.smoothTransition (2 - (2 / δ) ^ 2 * (1 - ‖v‖) ^ 2) * σ.drift v := by
  have h : σ.normalPlane v ∈ σ.normalPlane '' {v | |1 - ‖v‖| < δ} := ⟨v, hv, rfl⟩
  rw [bend, indicator_of_mem h, comp_apply, hinj.leftInvOn_invFunOn hv]

lemma isOpen_annulus (δ : ℝ) : IsOpen {v : UprightPlane | |1 - ‖v‖| < δ} :=
  isOpen_lt (continuous_abs.comp (continuous_const.sub continuous_norm)) continuous_const

lemma ne_zero_of_annulus {δ : ℝ} (hδ : δ < 1) {v : UprightPlane} (hv : |1 - ‖v‖| < δ) : v ≠ 0 := by
  rintro rfl
  simp at hv
  linarith

lemma contDiff_bend {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hinj : InjOn σ.normalPlane {v | |1 - ‖v‖| < δ})
    (hbij : ∀ v : UprightPlane, |1 - ‖v‖| < δ → Bijective (fderiv ℝ σ.normalPlane v)) :
    ContDiff ℝ ∞ (σ.bend δ) := by
  set O : Set UprightPlane := {v | |1 - ‖v‖| < δ} with hO
  have hOo : IsOpen O := isOpen_annulus δ
  have hK : ContMDiffOn 𝓘(ℝ, UprightPlane) 𝓘(ℝ, UprightPlane) ∞ σ.normalPlane O := fun v hv =>
    (σ.contDiffAt_normalPlane (ne_zero_of_annulus hδ1 hv)).1.contMDiffAt.contMDiffWithinAt
  set C : Set UprightPlane := σ.normalPlane '' {v | |1 - ‖v‖| ≤ 3 / 4 * δ}
  have hC : IsClosed C := by
    refine (IsCompact.image_of_continuousOn ?_ fun v hv =>
      (σ.contDiffAt_normalPlane
        (ne_zero_of_annulus hδ1 ?_)).1.continuousAt.continuousWithinAt).isClosed
    · refine isCompact_of_isClosed_isBounded (isClosed_le
        (continuous_abs.comp (continuous_const.sub continuous_norm)) continuous_const)
        ((isBounded_closedBall (x := (0 : UprightPlane)) (r := 2)).subset fun v hv => ?_)
      rw [mem_closedBall_zero_iff]
      linarith [(abs_le.1 (show |1 - ‖v‖| ≤ 3 / 4 * δ from hv)).1]
    · exact lt_of_le_of_lt hv (by linarith)
  refine contDiff_const.add (contDiff_iff_contDiffAt.2 fun y => ?_)
  by_cases hy : y ∈ σ.normalPlane '' O
  · obtain ⟨v, hv, rfl⟩ := hy
    obtain ⟨hmap, hinv⟩ := map_nhds_and_contMDiffAt_invFunOn hOo hK hinj hv
      (by rw [mfderiv_eq_fderiv]; exact hbij v hv)
    have hi : ContDiffAt ℝ ∞ (invFunOn σ.normalPlane O) (σ.normalPlane v) := hinv.contDiffAt
    have he : invFunOn σ.normalPlane O (σ.normalPlane v) = v := hinj.leftInvOn_invFunOn hv
    have hv0 := ne_zero_of_annulus hδ1 hv
    have hw : ContDiffAt ℝ ∞ (fun z : UprightPlane => 1 - ‖z‖) v :=
      contDiffAt_const.sub (contDiffAt_norm ℝ hv0)
    have hf : ContDiffAt ℝ ∞
        (fun z => Real.smoothTransition (2 - (2 / δ) ^ 2 * (1 - ‖z‖) ^ 2) * σ.drift z) v :=
      (Real.smoothTransition.contDiffAt.comp v
        (contDiffAt_const.sub (contDiffAt_const.mul (hw.pow 2)))).mul
        (σ.contDiffAt_normalPlane hv0).2
    rw [← he] at hf
    refine (hf.comp (σ.normalPlane v) hi).congr_of_eventuallyEq ?_
    filter_upwards [(hmap.symm ▸ image_mem_map (hOo.mem_nhds hv) :
      σ.normalPlane '' O ∈ 𝓝 (σ.normalPlane v))] with z hz
    exact indicator_of_mem hz _
  · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    have hyC : y ∉ C := by
      rintro ⟨v, hv, e⟩
      exact hy ⟨v, show |1 - ‖v‖| < δ from lt_of_le_of_lt hv (by linarith), e⟩
    filter_upwards [hC.isOpen_compl.mem_nhds hyC] with z hz
    refine indicator_apply_eq_zero.2 fun h => ?_
    obtain ⟨v, hv, rfl⟩ := h
    rw [comp_apply, hinj.leftInvOn_invFunOn hv]
    have hgt : 3 / 4 * δ < |1 - ‖v‖| := not_le.1 fun hle => hz (mem_image_of_mem _ hle)
    rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
    have : (3 / 4 * δ) ^ 2 ≤ (1 - ‖v‖) ^ 2 :=
      (pow_le_pow_left₀ (by linarith) hgt.le 2).trans_eq (sq_abs _)
    rw [sub_nonpos, div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ 2)]
    nlinarith

/-- The filling disc of the oval bent along the normal lines near it. -/
def bentFill (δ : ℝ) (v : UprightPlane) : Space := overPlane (σ.bend δ (σ.fill v)) (σ.fill v)

lemma injOn_bentFill (δ : ℝ) : InjOn (σ.bentFill δ) (closedBall 0 1) := fun v hv w hw e =>
  σ.injOn_fill hv hw <| by
    have e1 := congrArg (· 1) e
    have e2 := congrArg (· 2) e
    simp [bentFill, overPlane] at e1 e2
    ext i
    fin_cases i
    · exact e1
    · exact e2

lemma contDiffAt_bentFill {δ : ℝ} (hX : ContDiff ℝ ∞ (σ.bend δ)) {v : UprightPlane} (hv : ‖v‖ ≤ 1) :
    ContDiffAt ℝ ∞ (σ.bentFill δ) v := by
  have hf := σ.contDiffAt_fill hv
  have hc : ∀ j : Fin 2, ContDiffAt ℝ ∞ (fun v => σ.fill v j) v := fun j =>
    ((EuclideanSpace.proj j : UprightPlane →L[ℝ] ℝ).contDiff.contDiffAt.comp v hf :)
  refine contDiffAt_piLp _ |>.2 fun i => ?_
  fin_cases i
  · simpa [bentFill, overPlane, Function.comp_def] using hX.contDiffAt.comp v hf
  · simpa [bentFill, overPlane] using hc 0
  · simpa [bentFill, overPlane] using hc 1

lemma injective_fderiv_bentFill {δ : ℝ} (hX : ContDiff ℝ ∞ (σ.bend δ)) {v : UprightPlane}
    (hv : ‖v‖ ≤ 1) :
    Injective (fderiv ℝ (σ.bentFill δ) v) := by
  let π : Space →L[ℝ] UprightPlane := (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single 0 1) + (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single 1 1)
  have e : π ∘ σ.bentFill δ = σ.fill := funext fun y => by
    ext i
    fin_cases i <;> simp [π, bentFill, overPlane]
  have h := fderiv_comp v π.differentiableAt
    ((σ.contDiffAt_bentFill hX hv).differentiableAt (by simp))
  rw [e, π.fderiv] at h
  intro a b hab
  exact σ.injective_fderiv_fill hv ((congrArg (fun L => L a) h).trans
    ((congrArg π hab).trans (congrArg (fun L => L b) h).symm))

end UprightOval

/-- A closed disc in space, inside the rounded region but for its circle on the surface, squeezed
is a disc properly embedded in the handlebody. -/
lemma exists_squeezedDisc {P : UprightPlane → Space} (hP : ∀ v, ‖v‖ ≤ 1 → ContDiffAt ℝ ∞ P v)
    (hinj : InjOn P (closedBall 0 1)) (himm : ∀ v, ‖v‖ < 1 → Injective (fderiv ℝ P v))
    (hpos : ∀ v, ‖v‖ < 1 → 0 < rounded g (P v)) (hsphere : ∀ v, ‖v‖ = 1 → rounded g (P v) = 0) :
    ∃ d : openUnitDisc → standardHandlebodyUnion [g], ContMDiff (𝓡 2) (𝓡 3) ∞ d ∧
      (∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) d x)) ∧ Topology.IsClosedEmbedding d ∧
      ∀ x, (d x).1 = squeeze g (P x.1) ∧ unsqueeze g (d x).1 = P x.1 := by
  have hPc : ContinuousOn P (closedBall 0 1) := fun v hv =>
    (hP v (mem_closedBall_zero_iff.1 hv)).continuousAt.continuousWithinAt
  have hball : ∀ x : openUnitDisc, ‖(x : UprightPlane)‖ < 1 := fun x => mem_ball_zero_iff.1 x.2
  let d : openUnitDisc → standardHandlebodyUnion [g] := fun x =>
    ⟨squeeze g (P x.1), squeeze_mem (hpos _ (hball x))⟩
  have hd : ContMDiff (𝓡 2) (𝓡 3) ∞ d := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    intro x
    exact ((contDiffAt_squeeze (hpos _ (hball x))).comp x.1 (hP _ (hball x).le)).contMDiffAt.comp x
      contMDiff_subtype_val.contMDiffAt
  have hflat : ∀ x, unsqueeze g (d x).1 = P x.1 := fun x => unsqueeze_squeeze (hpos _ (hball x))
  have huc : Continuous fun p : standardHandlebodyUnion [g] => unsqueeze g p.1 :=
    continuous_iff_continuousAt.2 fun p => ContinuousAt.comp
      (f := (Subtype.val : standardHandlebodyUnion [g] → Space))
      (contDiffAt_unsqueeze p.2).continuousAt continuous_subtype_val.continuousAt
  refine ⟨d, hd, fun x => ?_, ⟨Topology.IsEmbedding.of_comp hd.continuous huc ?_, ?_⟩,
    fun x => ⟨rfl, hflat x⟩⟩
  · have e : (unsqueeze g ∘ Subtype.val) ∘ d = P ∘ Subtype.val := funext hflat
    have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) (unsqueeze g ∘ Subtype.val) (d x) := by
      refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
      exact (contDiffAt_unsqueeze (d x).2).contMDiffAt.comp (d x) contMDiff_subtype_val.contMDiffAt
    have h2 : mfderiv (𝓡 2) (𝓡 3) (P ∘ Subtype.val) x =
        (fderiv ℝ P x.1).comp (mfderiv (𝓡 2) (𝓡 2) Subtype.val x) := by
      rw [mfderiv_comp x ((hP _ (hball x).le).differentiableAt (by simp)).mdifferentiableAt
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)), mfderiv_eq_fderiv]
      rfl
    have h3 := mfderiv_comp x h1 (hd.mdifferentiableAt (by simp))
    rw [e, h2] at h3
    intro v w hvw
    exact (ManifoldOrientation.bijective_differential_val (I := 𝓡 2) _ x).1
      (himm _ (hball x) ((congrArg (fun L => L v) h3).trans
        ((congrArg (mfderiv (𝓡 3) (𝓡 3) (unsqueeze g ∘ Subtype.val) (d x)) hvw).trans
          (congrArg (fun L => L w) h3).symm)))
  · rw [show (fun p : standardHandlebodyUnion [g] => unsqueeze g p.1) ∘ d =
      (closedBall (0 : UprightPlane) 1).domRestrict P ∘ Set.inclusion ball_subset_closedBall from
        funext hflat]
    have : CompactSpace (closedBall (0 : UprightPlane) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    exact (hPc.domRestrict.isClosedEmbedding hinj.injective).isEmbedding.comp
      (Topology.IsEmbedding.inclusion _)
  · have e : range d = (fun p : standardHandlebodyUnion [g] => unsqueeze g p.1) ⁻¹'
        (P '' closedBall 0 1) := by
      ext p
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.1, ball_subset_closedBall x.2, (hflat x).symm⟩
      · rintro ⟨v, hv, e⟩
        rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with h | h
        · exact ⟨⟨v, mem_ball_zero_iff.2 h⟩, Subtype.ext <| by
            show squeeze g (P v) = p.1
            rw [e, squeeze_unsqueeze p.2]⟩
        · exact absurd ((congrArg (rounded g) e).symm.trans (hsphere v h))
            (rounded_unsqueeze_pos p.2).ne'
    rw [e]
    exact ((isCompact_closedBall _ _).image_of_continuousOn hPc).isClosed.preimage huc

namespace UprightOval

variable (σ : UprightOval g)

/-- A width of bending for which the bent disc is inside but for its circle, is made of pieces of
the normal lines near the oval, and no wider than the band of the collar. -/
lemma exists_bending :
    ∃ δ, 0 < δ ∧ δ ≤ StandardCollar.width g ∧ δ < 1 ∧
      InjOn σ.normalPlane {v | |1 - ‖v‖| < δ} ∧
      (∀ v : UprightPlane, |1 - ‖v‖| < δ → Bijective (fderiv ℝ σ.normalPlane v)) ∧
      (∀ w ∈ Ioc 0 δ, σ.IsSmallPush w) ∧
      (∀ v v' : UprightPlane, ‖v‖ < 1 → |1 - ‖v'‖| < δ → σ.fill v = σ.normalPlane v' →
        ∃ t, ∃ w ∈ Ioc 0 δ, ‖v'‖ = 1 - w ∧ σ.bentFill δ v =
          σ.pushed (1 - Real.smoothTransition (2 - (2 / δ) ^ 2 * w ^ 2)) w t) ∧
      (∀ v, ‖v‖ < 1 → 0 < rounded g (σ.bentFill δ v)) ∧
      ∀ v, ‖v‖ = 1 → rounded g (σ.bentFill δ v) = 0 := by
  obtain ⟨δ₀, hδ₀, hδw, hsmall⟩ := σ.exists_isSmallPush one_pos
  obtain ⟨δ₁, hδ₁, hδ₁1, hinj₁, hbij₁, hout₁⟩ := σ.exists_normalChart
  set δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt hδ₁1
  have hOsub : ∀ v : UprightPlane, |1 - ‖v‖| < δ → |1 - ‖v‖| < δ₁ := fun v hv =>
    hv.trans_le (min_le_right _ _)
  have hinj : InjOn σ.normalPlane {v | |1 - ‖v‖| < δ} := hinj₁.mono hOsub
  have hpush : ∀ w ∈ Ioc 0 δ, σ.IsSmallPush w := fun w hw =>
    (hsmall w ⟨hw.1, hw.2.trans (min_le_left _ _)⟩).1
  have hnear : ∀ v v' : UprightPlane, ‖v‖ < 1 → |1 - ‖v'‖| < δ → σ.fill v = σ.normalPlane v' →
      ∃ t, ∃ w ∈ Ioc 0 δ, ‖v'‖ = 1 - w ∧ σ.bentFill δ v =
        σ.pushed (1 - Real.smoothTransition (2 - (2 / δ) ^ 2 * w ^ 2)) w t := by
    intro v v' hv hv' e
    have hv'1 : ‖v'‖ < 1 := by
      by_contra hle
      have h := hout₁ v' (hOsub v' hv') (not_lt.1 hle)
      rw [← e, σ.rounded_fill hv.le] at h
      nlinarith [pow_lt_one₀ (norm_nonneg v) hv two_ne_zero,
        pow_pos (σ.stretch_pos _ (mem_Icc_of_norm_le hv.le)) 2]
    obtain ⟨t, ht⟩ := exists_smul_circlePoint (ne_zero_of_annulus hδ1 hv')
    refine ⟨t, 1 - ‖v'‖, ⟨by linarith, (abs_lt.1 hv').2.le⟩, by ring, ?_⟩
    rw [bentFill, e, σ.bend_normalPlane hinj hv']
    conv_lhs => rw [ht]
    have hr : 0 < ‖v'‖ := norm_pos_iff.2 (ne_zero_of_annulus hδ1 hv')
    rw [show ‖‖v'‖ • (!₂[cn t, sn t] : UprightPlane)‖ = ‖v'‖ by rw [← ht]]
    simpa using σ.overPlane_normalPlane hr t
      (1 - Real.smoothTransition (2 - (2 / δ) ^ 2 * (1 - ‖v'‖) ^ 2))
  refine ⟨δ, hδ, (min_le_left _ _).trans hδw, hδ1, hinj, fun v hv => hbij₁ v (hOsub v hv), hpush,
    hnear, fun v hv => ?_, fun v hv => ?_⟩
  · by_cases h : σ.fill v ∈ σ.normalPlane '' {v | |1 - ‖v‖| < δ}
    · obtain ⟨v', hv', e⟩ := h
      obtain ⟨t, w, hw, -, hPv⟩ := hnear v v' hv hv' e.symm
      rw [hPv]
      exact ((hpush w hw).rounded_mem _ ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
        sub_le_self _ (Real.smoothTransition.nonneg _)⟩ t).1
    · rw [bentFill, bend, indicator_of_notMem h, add_zero, σ.rounded_fill hv.le]
      nlinarith [pow_lt_one₀ (norm_nonneg v) hv two_ne_zero,
        pow_pos (σ.stretch_pos _ (mem_Icc_of_norm_le hv.le)) 2]
  · have hv' : |1 - ‖v‖| < δ := by simp [hv, hδ]
    rw [bentFill, ← σ.normalPlane_of_norm_eq_one hv, σ.bend_normalPlane hinj hv']
    obtain ⟨t, ht⟩ := exists_smul_circlePoint (ne_zero_of_annulus hδ1 hv')
    simp [drift, hv]
    rw [ht, hv, σ.overPlane_normalPlane_abscissa one_pos, sub_self, pushed_zero, rounded_point]

/-- The planar parts of the oval pushed a little are inside it. -/
lemma exists_fill_eq {τ : ℝ} (hτ : σ.IsSmallPush τ) (t : ℝ) :
    ∃ v, ‖v‖ < 1 ∧ σ.fill v = σ.normalPlane ((1 - τ) • !₂[cn t, sn t]) := by
  obtain ⟨a, ha, hay⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
    σ.contDiff_ordinate.continuous.continuousOn (hτ.inside (cn t) (cn_mem t))
  set z := sn t * σ.stretch (cn t) * (1 - 2 * τ) with hz
  have haI : a ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self ha
  have hΦ := σ.stretch_pos a haI
  have h1 := (hτ.rounded_mem 1 ⟨zero_le_one, le_rfl⟩ t).1
  rw [rounded, profile_congr (q' := σ.base a) (by simp [pushed, base])
    (by simp [pushed, base, hay]), UprightOval.base, σ.profile_eq a haI] at h1
  simp [pushed, ← hz] at h1
  refine ⟨!₂[a, z / σ.stretch a], ?_, ?_⟩
  · rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_plane]
    simp [div_pow]
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ (pow_pos hΦ 2)]
    linarith
  · have hp := σ.overPlane_normalPlane_abscissa (r := 1 - τ) (by linarith [hτ.lt_half]) t
    rw [sub_sub_cancel] at hp
    ext i
    fin_cases i
    · simpa [overPlane, pushed, fill, hay] using (congrArg (· 1) hp).symm
    · simpa [overPlane, pushed, fill, hz, hΦ.ne'] using (congrArg (· 2) hp).symm

/-- The oval bounds a meridian disc of the standard collar. -/
theorem exists_isMeridianDisc {γ : SimpleClosedCurve (𝓡 2) (Surface g)}
    (hγ : incl '' γ.range = range σ.point) :
    ∃ d, IsMeridianDisc (StandardCollar.isBoundaryCollar g) γ d := by
  obtain ⟨γ₀, hγ₀⟩ := σ.exists_curve
  have hrange : γ.range = γ₀.range := isEmbedding_incl.injective.image_injective <| by
    rw [hγ]
    ext q
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨γ₀ t, ⟨t, rfl⟩, hγ₀ t⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, (hγ₀ t).symm⟩
  obtain ⟨δ, hδ, hδw, hδ1, hinj, hbij, hpush, hnear, hpos, hsphere⟩ := σ.exists_bending
  have hX := σ.contDiff_bend hδ hδ1 hinj hbij
  obtain ⟨d, hd, himm, hemb, hdx⟩ := exists_squeezedDisc (fun v => σ.contDiffAt_bentFill hX)
    (σ.injOn_bentFill δ) (fun v hv => σ.injective_fderiv_bentFill hX hv.le) hpos hsphere
  refine ⟨d, hd, himm, hemb, ?_⟩
  -- heights below which only the bent part is met
  have hκw : δ / 2 < 2 * StandardCollar.width g := by
    linarith [(StandardCollar.width_spec g).1]
  have hband : ∀ a, (a, δ / 2) ∈ StandardCollar.band g := fun a =>
    ⟨mem_univ _, by linarith [(StandardCollar.width_spec g).1], hκw⟩
  obtain ⟨m, hm, hmle⟩ := (isCompact_univ (X := Surface g)).exists_forall_le' (a := 0)
    (f := fun a => rounded g (StandardCollar.normalMap g (a, δ / 2)))
    (((contDiff_rounded g).continuous.comp ((StandardCollar.contMDiff_normalMap g).continuous.comp
      (continuous_id.prodMk continuous_const))).continuousOn)
    fun a _ => (StandardCollar.rounded_normalMap_pos_iff g (hband a)).2 (half_pos hδ)
  set O' : Set UprightPlane := σ.normalPlane '' {v | |1 - ‖v‖| < δ / 2}
  have hO' : IsOpen O' := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv' : |1 - ‖v‖| < δ := by linarith [(show |1 - ‖v‖| < δ / 2 from hv)]
    rw [← (map_nhds_and_contMDiffAt_invFunOn (isOpen_annulus δ)
      (fun z hz => (σ.contDiffAt_normalPlane
        (ne_zero_of_annulus hδ1 hz)).1.contMDiffAt.contMDiffWithinAt) hinj hv'
      (by rw [mfderiv_eq_fderiv]; exact hbij v hv')).1]
    exact image_mem_map ((isOpen_annulus _).mem_nhds hv)
  have hfc : ContinuousOn σ.fill (closedBall 0 1) := fun v hv => (σ.contDiffAt_fill
    (mem_closedBall_zero_iff.1 hv)).continuousAt.continuousWithinAt
  obtain ⟨m', hm', hm'le⟩ := ((isCompact_closedBall (0 : UprightPlane) 1).of_isClosed_subset
      (hfc.preimage_isClosed_of_isClosed isClosed_closedBall hO'.isClosed_compl)
      inter_subset_left).exists_forall_le' (a := 0)
    ((contDiff_rounded g).continuous.comp_continuousOn (f := σ.bentFill δ) fun v hv =>
      (σ.contDiffAt_bentFill hX (mem_closedBall_zero_iff.1 hv.1)).continuousAt.continuousWithinAt)
    fun v hv => hpos v ((mem_closedBall_zero_iff.1 hv.1).lt_of_ne fun h => hv.2
      ⟨v, by simp [h, hδ], σ.normalPlane_of_norm_eq_one h⟩)
  have hL := (StandardCollar.level_spec g).1
  refine ⟨⟨max (1 / 2) (1 - min m m' / StandardCollar.level g), lt_max_of_lt_left (by norm_num),
    max_lt (by norm_num) (by linarith [div_pos (lt_min hm hm') hL])⟩, ?_⟩
  have hlow : ∀ u : openUnitInterval, max (1 / 2) (1 - min m m' / StandardCollar.level g) < u →
      StandardCollar.level g * (1 - u) < min m m' := fun u hu => by
    have h := (le_max_right _ _).trans_lt hu
    have h2 : StandardCollar.level g * (1 - min m m' / StandardCollar.level g) <
        StandardCollar.level g * u := mul_lt_mul_of_pos_left h hL
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hL.ne'] at h2
    linarith
  have hone : ∀ w : ℝ, |w| ≤ δ / 2 →
      Real.smoothTransition (2 - (2 / δ) ^ 2 * w ^ 2) = 1 := fun w hw => by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_sub_comm, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hδ 2)]
    nlinarith [sq_abs w, pow_le_pow_left₀ (abs_nonneg w) hw 2]
  have hnormal : ∀ t w, σ.pushed 0 w t = StandardCollar.normalMap g (γ₀ t, w) := fun t w =>
    (σ.normalMap_eq_pushed hγ₀ w t).symm
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨a, u⟩, ⟨-, hu⟩, e⟩
    have hy := StandardCollar.sink_spec g (StandardCollar.levelPoint_snd_mem g (a, u))
    set y := StandardCollar.sink g (StandardCollar.levelPoint g (a, u))
    have hya : y.1 = a := congrArg Prod.fst hy.2
    have hyP : StandardCollar.normalMap g y = σ.bentFill δ x.1 := by
      rw [← (hdx x).2, ← e]
      exact (unsqueeze_squeeze (StandardCollar.rounded_pos g (a, u))).symm
    have hlt : rounded g (σ.bentFill δ x.1) < m' := by
      rw [← hyP, StandardCollar.rounded_normalMap_sink]
      exact (hlow u hu).trans_le (min_le_right _ _)
    obtain ⟨v', hv', hev⟩ : σ.fill x.1 ∈ O' := by
      by_contra hn
      exact hlt.not_ge (hm'le x.1 ⟨ball_subset_closedBall x.2, hn⟩)
    have hv'2 : |1 - ‖v'‖| < δ / 2 := hv'
    obtain ⟨t, w, hw, hnw, hPv⟩ := hnear x.1 v' (mem_ball_zero_iff.1 x.2) (by linarith) hev.symm
    rw [hnw, sub_sub_cancel] at hv'2
    rw [hone w hv'2.le, sub_self, hnormal] at hPv
    have hyb := (StandardCollar.width_spec g).2.1 hy.1
      (show (γ₀ t, w) ∈ StandardCollar.band g from ⟨mem_univ _,
        by linarith [hw.1, (StandardCollar.width_spec g).1],
        by linarith [(abs_lt.1 hv'2).2]⟩) (hyP.trans hPv)
    exact ⟨(a, u), ⟨hrange ▸ ⟨t, (hya.symm.trans (congrArg Prod.fst hyb)).symm⟩, hu⟩, e⟩
  · rintro ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩
    obtain ⟨t, rfl⟩ : a ∈ γ₀.range := hrange ▸ ha
    refine ⟨?_, ⟨(γ₀ t, u), ⟨mem_univ _, hu⟩, rfl⟩⟩
    have hy := StandardCollar.sink_spec g (StandardCollar.levelPoint_snd_mem g (γ₀ t, u))
    set y := StandardCollar.sink g (StandardCollar.levelPoint g (γ₀ t, u)) with hy_def
    obtain ⟨b, τ⟩ := y
    obtain rfl : b = γ₀ t := congrArg Prod.fst hy.2
    have hr0 : 0 < rounded g (StandardCollar.normalMap g (γ₀ t, τ)) := by
      rw [hy_def, StandardCollar.rounded_normalMap_sink]
      exact (StandardCollar.levelPoint_snd_mem g (γ₀ t, u)).1
    have hτ0 : 0 < τ := (StandardCollar.rounded_normalMap_pos_iff g hy.1).1 hr0
    have hτ : τ < δ / 2 := by
      refine ((StandardCollar.strictMonoOn_rounded_normalMap g (γ₀ t)).lt_iff_lt hy.1.2
        (hband (γ₀ t)).2).1 ?_
      refine lt_of_eq_of_lt ?_
        ((hlow u hu).trans_le ((min_le_left _ _).trans (hmle _ (mem_univ _))))
      rw [hy_def, StandardCollar.rounded_normalMap_sink]
    have hr : 0 < 1 - τ := by linarith
    obtain ⟨v, hv1, hK⟩ := σ.exists_fill_eq (hpush τ ⟨hτ0, by linarith⟩) t
    set v' : UprightPlane := (1 - τ) • !₂[cn t, sn t] with hv'
    have hn' : ‖v'‖ = 1 - τ := by
      rw [hv', norm_smul, norm_circlePoint, mul_one, Real.norm_of_nonneg hr.le]
    have hO : |1 - ‖v'‖| < δ := by
      rw [hn', sub_sub_cancel, abs_of_pos hτ0]; linarith
    refine ⟨⟨v, mem_ball_zero_iff.2 hv1⟩, Subtype.ext ?_⟩
    rw [(hdx _).1]
    show squeeze g (σ.bentFill δ v) = squeeze g (StandardCollar.normalMap g
      (StandardCollar.sink g (StandardCollar.levelPoint g (γ₀ t, u))))
    rw [← hy_def]
    refine congrArg (squeeze g) ?_
    show overPlane (σ.bend δ (σ.fill v)) (σ.fill v) = _
    rw [hK, σ.bend_normalPlane hinj hO, hn', sub_sub_cancel,
      hone τ (by rw [abs_of_pos hτ0]; exact hτ.le), ← hnormal, hv']
    simpa using σ.overPlane_normalPlane hr t 0

end UprightOval

end Canon.StandardSurface

end
