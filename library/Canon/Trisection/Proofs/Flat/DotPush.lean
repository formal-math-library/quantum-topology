/-
A band about a meridian pushed off along a collar and along the handle.
-/
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.FamilyShift
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.LevelSign
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.SurfaceLink
import Canon.Trisection.Proofs.Flat.DotLoops

/-!
# The pushed meridian

The core of a band about the meridian of a handle, pushed a little along a collar of the surface,
is deformed through curves on the positive side near the handle to the meridian pushed in the
coordinates of the handle; the direction across the band turns to the one along the rim.

## Main definitions

* `HandleCalculus.Flat.pushCurve`, `HandleCalculus.Flat.pushField`: the segments.

## Main results

* `HandleCalculus.Flat.exists_push`: for small pushes they are framed loops on the positive side.
-/

open Set Function Filter Real
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace HandleCalculus.Flat

open Canon Canon.SurgeryDiagram
open Canon.RegularFunction (incl unitLoop)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {w : BraidWord (n + 1)} (k : Fin (codeWord w).length)

/-- The differential of the coordinates inverts that of the handle point. -/
theorem fderiv_handleCoords_fderiv {q : ℝ × ℝ × ℝ} (hq : q ∈ handleBox) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (handleCoords w k) (handlePoint w k q) (fderiv ℝ (handlePoint w k) q v) = v := by
  have hG := ((contDiffAt_handleCoords w k
    (handleCoords_handlePoint_of_mem w k hq).1).differentiableAt (by simp)).hasFDerivAt
  have hF := ((contDiff_handlePoint w k).differentiable (by simp) q).hasFDerivAt
  have hev : (handleCoords w k ∘ handlePoint w k) =ᶠ[𝓝 q] id := by
    have h := abs_le_of_mem_handleBox hq
    filter_upwards [(isOpen_lt (show Continuous fun p : ℝ × ℝ × ℝ => |p.1| + |p.2.1| by fun_prop)
      continuous_const).mem_nhds h.1] with p hp
    exact (handleCoords_handlePoint w k
      ⟨by linarith [abs_nonneg p.2.1, show |p.1| + |p.2.1| < 4 from hp],
        by linarith [abs_nonneg p.1, show |p.1| + |p.2.1| < 4 from hp]⟩).2
  exact DFunLike.congr_fun
    (((hG.comp q hF).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id q)) v

/-- In the plane of the meridian the function is stationary along the rim. -/
theorem fderiv_surfaceFun_along {W H : ℝ} (h : |W| < 4 ∧ |H| < 5) :
    fderiv ℝ (surfaceFun w) (handlePoint w k (0, W, H))
      (fderiv ℝ (handlePoint w k) (0, W, H) (1, 0, 0)) = 0 := by
  set f : ℝ → ℝ := fun s => surfaceFun w (handlePoint w k (s, W, H))
  have hl : HasDerivAt (fun s : ℝ => (s, W, H)) (1, 0, 0) 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk ((hasDerivAt_const 0 W).prodMk (hasDerivAt_const 0 H))
  have hd : HasDerivAt f (fderiv ℝ (surfaceFun w) (handlePoint w k (0, W, H))
      (fderiv ℝ (handlePoint w k) (0, W, H) (1, 0, 0))) 0 :=
    ((contDiff_surfaceFun w).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (((contDiff_handlePoint w k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hl)
  have heven : f =ᶠ[𝓝 0] fun s => f (-s) := by
    filter_upwards [(isOpen_lt (show Continuous fun s : ℝ => |s| + |W| by fun_prop)
      continuous_const).mem_nhds (show |(0 : ℝ)| + |W| < 4 by simpa using h.1)] with s hs
    show surfaceFun w (handlePoint w k (s, W, H)) = surfaceFun w (handlePoint w k (-s, W, H))
    rw [surfaceFun_handlePoint w k ⟨hs, h.2⟩,
      surfaceFun_handlePoint w k ⟨by rw [abs_neg]; exact hs, h.2⟩]
    simp only [bump, holeDist, neg_sq]
  have hd' := ((hd.comp_of_eq (0 : ℝ) (hasDerivAt_neg' 0) (by simp)).congr_of_eventuallyEq
    heven).unique hd
  linarith

/-- The rate at which a push along the meridian raises the function is positive. -/
theorem push_rate_pos {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    0 < weight ((y - 1) ^ 2) * (1 - 2 * y) +
      2 * y * (y - 1) * (1 - 4 * y) * deriv weight ((y - 1) ^ 2) := by
  obtain ⟨h0, h1⟩ := hy
  rcases le_or_gt y (1 / 4) with h | h
  · have hρ : 3 / 8 < (y - 1) ^ 2 := by nlinarith
    have hz : deriv weight ((y - 1) ^ 2) = 0 := by
      have e : weight =ᶠ[𝓝 ((y - 1) ^ 2)] fun _ => (1 : ℝ) :=
        (lt_mem_nhds hρ).mono fun _ hr => weight_eq_one hr.le
      rw [e.deriv_eq, deriv_const]
    rw [hz, weight_eq_one hρ.le]
    linarith
  · have hw' := monotone_weight.deriv_nonneg (x := (y - 1) ^ 2)
    have hc : 0 < 2 * y * (y - 1) * (1 - 4 * y) := by
      have := mul_pos (show (0 : ℝ) < 2 * y by linarith)
        (mul_pos (show 0 < 1 - y by linarith) (show 0 < 4 * y - 1 by linarith))
      linarith
    rcases h1.eq_or_lt with rfl | h2
    · rw [show ((1 : ℝ) / 2 - 1) ^ 2 = 1 / 4 by norm_num, hasDerivAt_weight_rim.deriv, weight_rim]
      norm_num
    · linarith [mul_pos (weight_pos (show 1 / 4 < (y - 1) ^ 2 by nlinarith))
        (show 0 < 1 - 2 * y by linarith), mul_nonneg hc.le hw']

/-- The first loop. -/
theorem dotLoop_zero (ε t : ℝ) : dotLoop ε 0 t =
    (0, -(sin (2 * π * t) * meridianAmp (cos (2 * π * t)) * (1 + ε)),
      1 / 4 - (1 / 4 + ε) * cos (2 * π * t) -
        (sin (2 * π * t) * meridianAmp (cos (2 * π * t)) * (1 + ε)) ^ 2) := by
  have h0 : ∀ x : ℝ, x ≤ 0 → smoothTransition x = 0 := fun _ => smoothTransition.zero_of_nonpos
  norm_num [dotLoop, dotPoint, dotWidth, dotStretch, h0]
  constructor <;> ring

theorem dotLoop_zero_mem_box (t : ℝ) : dotLoop 0 0 t ∈ handleBox := by
  rw [dotLoop_zero_zero]
  exact handleCore_subset (meridianDisc_mem_core (RegularFunction.norm_unitLoop _).le)

/-- Pushing the meridian in the coordinates of the handle raises the function. -/
theorem exists_deriv_push_pos (t : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (fun ε => surfaceFun w (handlePoint w k (dotLoop ε 0 t))) d 0 := by
  set C := cos (2 * π * t) with hC
  set S := sin (2 * π * t)
  set A := S * meridianAmp C
  set y₀ := (1 - C) / 4 with hy₀
  have hy : y₀ ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [cos_le_one (2 * π * t)], by linarith [neg_one_le_cos (2 * π * t)]⟩
  have hA : A ^ 2 = y₀ * weight ((y₀ - 1) ^ 2) := by
    rw [sq_sin_mul_meridianAmp (cos_sq_add_sin_sq _), potential, holeDist, ← hC, ← hy₀]
    norm_num
  have hW : A ^ 2 ≤ 1 / 2 := hA ▸ (mul_le_of_le_one_right hy.1 (weight_le_one _)).trans hy.2
  have hlin : HasDerivAt (fun ε : ℝ => 1 / 4 - (1 / 4 + ε) * C) (-C) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_add (1 / 4)).mul_const C).const_sub (1 / 4)).congr_deriv
      (by ring)
  have hρ : HasDerivAt (fun ε : ℝ => (1 / 4 - (1 / 4 + ε) * C - 1) ^ 2) (2 * (y₀ - 1) * -C) 0 :=
    ((hlin.sub_const 1).fun_pow 2).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, hy₀]
      ring)
  have hpot : HasDerivAt (fun ε : ℝ => potential 0 (1 / 4 - (1 / 4 + ε) * C))
      (-C * weight ((y₀ - 1) ^ 2) +
        y₀ * (deriv weight ((y₀ - 1) ^ 2) * (2 * (y₀ - 1) * -C))) 0 := by
    have hw : HasDerivAt weight (deriv weight ((y₀ - 1) ^ 2)) ((y₀ - 1) ^ 2) :=
      (contDiff_weight.differentiable (by simp) _).hasDerivAt
    have e0 : 1 / 4 - (1 / 4 + (0 : ℝ)) * C = y₀ := by rw [hy₀]; ring
    refine ((hlin.fun_mul (hw.comp_of_eq (0 : ℝ) hρ (by rw [e0]))).congr_deriv (by
      simp only [Function.comp_apply, e0])).congr_of_eventuallyEq (.of_forall fun ε => ?_)
    simp [potential, holeDist, Function.comp_apply]
  have hsq : HasDerivAt (fun ε : ℝ => (A * (1 + ε)) ^ 2) (2 * A ^ 2) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_add 1).const_mul A).fun_pow 2).congr_deriv
      (by norm_num; ring)
  refine ⟨_, ?_, ((hsq.fun_sub hpot).const_mul handleScale).congr_of_eventuallyEq ?_⟩
  · refine mul_pos handleScale_pos ((push_rate_pos hy).trans_eq ?_)
    rw [hA, show C = 1 - 4 * y₀ by rw [hy₀]; ring]
    ring
  · have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < 1 / 8 :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 8)
    filter_upwards [hev] with ε hε
    rw [abs_lt] at hε
    have hW2 : (A * (1 + ε)) ^ 2 ≤ 1 := by
      rw [mul_pow]
      exact (mul_le_mul hW (pow_le_pow_left₀ (by linarith) (by linarith : 1 + ε ≤ 9 / 8) 2)
        (sq_nonneg _) (by norm_num)).trans (by norm_num)
    have hlC : |(1 / 4 + ε) * C| ≤ 3 / 8 := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 / 4 + ε)]
      exact (mul_le_of_le_one_right (by linarith) (abs_cos_le_one _)).trans (by linarith)
    rw [abs_le] at hlC
    rw [dotLoop_zero, surfaceFun_handlePoint w k, bump_sub_eq]
    · simp only [neg_sq, sub_add_cancel]
      rfl
    · rw [neg_sq]; linarith
    · refine ⟨?_, abs_lt.2 ⟨by linarith, by linarith [sq_nonneg (A * (1 + ε))]⟩⟩
      simp only [abs_zero, zero_add, abs_neg]
      exact (abs_le_one_iff_mul_self_le_one.2 (by linarith [sq (A * (1 + ε))])).trans_lt
        (by norm_num)

variable {k}

section collar

variable (C : (surfaceFunction w).LevelCollar) (b : SignedBand (surfaceFunction w).ZeroSet)

/-- The direction across a band is along the surface. -/
theorem fderiv_thickBand_kills (t x y : ℝ) :
    fderiv ℝ (surfaceFun w) (C.layerCollar.levelCore b 0 t)
      (fderiv ℝ (C.layerCollar.thickBand b 0) ((t, 0), 0) ((x, y), 0)) = 0 := by
  have hl : HasDerivAt (fun s : ℝ => (((t, (0 : ℝ)) + s • (x, y), (0 : ℝ)) : (ℝ × ℝ) × ℝ))
      ((x, y), 0) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).smul_const (x, y)).const_add _).congr_deriv (one_smul _ _)).prodMk
      (hasDerivAt_const _ _)
  have hd : HasDerivAt (fun s : ℝ =>
      C.layerCollar.thickBand b 0 (((t, (0 : ℝ)) + s • (x, y), (0 : ℝ))))
      (fderiv ℝ (C.layerCollar.thickBand b 0) ((t, 0), 0) ((x, y), 0)) 0 :=
    ((C.layerCollar.contDiff_thickBand b 0).differentiable (by simp)
      _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  refine (((contDiff_surfaceFun w).differentiable (by simp)
    _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd
      (by simp [LayerCollar.levelCore])).unique ?_
  refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => ?_)
  show surfaceFun w (C.toFun (b.band _, 0 + 0)) = 0
  rw [add_zero, C.apply_zero]
  exact RegularFunction.toFun_incl (f := surfaceFunction w) _

/-- Pushing along the collar raises the function. -/
theorem exists_deriv_rise_pos (t : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (fun s => surfaceFun w (C.layerCollar.levelCore b s t)) d 0 := by
  set A := fderiv ℝ (C.layerCollar.thickBand b 0) ((t, 0), 0)
  set L := fderiv ℝ (surfaceFun w) (C.layerCollar.levelCore b 0 t)
  have hd : HasDerivAt (fun s => C.layerCollar.thickBand b 0 ((t, 0), s)) (A ((0, 0), 1)) 0 :=
    ((C.layerCollar.contDiff_thickBand b 0).differentiable (by simp)
      _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) ((t, (0 : ℝ)) : ℝ × ℝ)).prodMk (hasDerivAt_id' (0 : ℝ)))
  have he : ∀ s, C.layerCollar.levelCore b s t = C.layerCollar.thickBand b 0 ((t, 0), s) :=
    fun s => by simp [LayerCollar.levelCore, LayerCollar.thickBand]
  have hline : HasDerivAt (fun s => surfaceFun w (C.layerCollar.levelCore b s t))
      (L (A ((0, 0), 1))) 0 := by
    refine (((contDiff_surfaceFun w).differentiable (by simp)
      _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd (he 0)).congr_of_eventuallyEq
        (.of_forall fun s => ?_)
    show surfaceFun w _ = surfaceFun w _
    rw [he s]
  have h0 : surfaceFun w (C.layerCollar.levelCore b 0 t) = 0 := by
    rw [LayerCollar.levelCore_apply]
    show surfaceFun w (C.toFun _) = 0
    rw [C.apply_zero]
    exact RegularFunction.toFun_incl (f := surfaceFunction w) _
  have hne : L (A ((0, 0), 1)) ≠ 0 := fun hz => by
    refine fderiv_surfaceFun_ne_zero w _ h0 (ContinuousLinearMap.ext fun N => ?_)
    obtain ⟨v, rfl⟩ : ∃ v, A v = N := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) (by simp)).1 (C.layerCollar.injective_fderiv_thickBand b 0 _) N
    obtain ⟨⟨x, y⟩, z⟩ := v
    rw [show (((x, y), z) : (ℝ × ℝ) × ℝ) = ((x, y), 0) + z • ((0, 0), 1) by simp, map_add,
      map_smul, map_add, map_smul, fderiv_thickBand_kills C b t x y, hz]
    simp
  refine ⟨_, hne.symm.lt_of_le (ge_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.1 hline).mono_left (nhdsGT_le_nhdsNE 0)) ?_), hline⟩
  filter_upwards [self_mem_nhdsWithin] with s (hs : (0 : ℝ) < s)
  rw [slope_def_field, h0, sub_zero, sub_zero, LayerCollar.levelCore_apply]
  exact (div_pos ((C.pos_iff _ s).2 hs) hs).le

variable (k) (g : CircleReparam)

/-- The segment from the core pushed along the collar to the pushed meridian. -/
def pushCurve (ε v t : ℝ) : E3 :=
  (1 - v) • C.layerCollar.levelCore b ε t + v • handlePoint w k (dotLoop ε 0 (g.toFun t))

/-- The segment from the direction across to the one along the rim, with the sign `σ`. -/
def pushField (σ ε v t : ℝ) : E3 :=
  (1 - v) • C.layerCollar.across b ε t +
    (v * σ) • fderiv ℝ (handlePoint w k) (dotLoop ε 0 (g.toFun t)) (1, 0, 0)

theorem contDiff_pushCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a v c : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun x => pushCurve k C b g (a x) (v x) (c x) :=
  ((contDiff_const.sub hv).smul ((C.layerCollar.contDiff_levelCore b).comp (ha.prodMk hc))).add
    (hv.smul ((contDiff_handlePoint w k).comp
      (contDiff_dotLoop ha contDiff_const (g.smooth.comp hc))))

theorem contDiff_pushField (σ : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a v c : E → ℝ} (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun x => pushField k C b g σ (a x) (v x) (c x) := by
  have e : ∀ z t, C.layerCollar.across b z t =
      fderiv ℝ (C.layerCollar.thickBand b 0) ((t, 0), z) ((0, 1), 0) := fun z t => by
    simp only [LayerCollar.across, C.layerCollar.fderiv_thickBand_apply]
    rw [add_zero, zero_add]
  simp only [pushField, e]
  exact ((contDiff_const.sub hv).smul
    ((((C.layerCollar.contDiff_thickBand b 0).fderiv_right le_rfl).comp
      ((hc.prodMk contDiff_const).prodMk ha)).clm_apply contDiff_const)).add
    ((hv.mul contDiff_const).smul ((((contDiff_handlePoint w k).fderiv_right le_rfl).comp
      (contDiff_dotLoop ha contDiff_const (g.smooth.comp hc))).clm_apply contDiff_const))

theorem periodic_pushCurve (ε v : ℝ) : Periodic (pushCurve k C b g ε v) 1 := fun t => by
  simp only [pushCurve, C.layerCollar.periodic_levelCore b ε t, g.map_add_one,
    periodic_dotLoop ε 0 (g.toFun t)]

theorem periodic_pushField (σ ε v : ℝ) : Periodic (pushField k C b g σ ε v) 1 := fun t => by
  simp only [pushField, LayerCollar.across, C.layerCollar.fderiv_thickBand_add_one,
    g.map_add_one, periodic_dotLoop ε 0 (g.toFun t)]

variable {k C b g}

/-- **A band about the meridian, pushed a little**, gives framed loops on the positive side near
the handle down to the meridian pushed in the coordinates of the handle. -/
theorem exists_push
    (hcore : ∀ t, b.core t = (handledSphere w).meridian k (1 / 2 - g.toFun t)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ Icc (0 : ℝ) 1,
      (∀ t, 0 < surfaceFun w (pushCurve k C b g ε v t) ∧
        pushCurve k C b g ε v t ∈ handleWindow w k ∧
        LinearIndependent ℝ ![deriv (pushCurve k C b g ε v) t, pushField k C b g σ ε v t]) ∧
      ∀ s t, pushCurve k C b g ε v s = pushCurve k C b g ε v t → ∃ m : ℤ, t = s + m := by
  set q₀ := fun t => dotLoop 0 0 (g.toFun t) with hq₀
  set γ := fun t => handlePoint w k (q₀ t) with hγ
  have hbox : ∀ t, q₀ t ∈ handleBox := fun t => dotLoop_zero_mem_box _
  have hl0 : ∀ t, C.layerCollar.levelCore b 0 t = γ t := fun t => by
    rw [LayerCollar.levelCore_apply]
    show C.toFun _ = _
    rw [C.apply_zero, hcore, hγ, hq₀]
    show handlePoint w k (meridianDisc _) = handlePoint w k (dotLoop 0 0 _)
    rw [dotLoop_zero_zero]
  have hG0 : ∀ v t, pushCurve k C b g 0 v t = γ t := fun v t => by
    rw [pushCurve, hl0 t]
    show (1 - v) • γ t + v • γ t = γ t
    rw [← add_smul, sub_add_cancel, one_smul]
  set G := pushCurve k C b g with hG
  have hGs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2 :=
    contDiff_pushCurve k C b g contDiff_fst contDiff_snd.fst contDiff_snd.snd
  set D := fun ε v t => deriv (fun x => G x v t) ε with hD
  have hGd : ∀ ε v t, HasDerivAt (fun x => G x v t) (D ε v t) ε := fun ε v t =>
    ((contDiff_pushCurve k C b g (a := fun x : ℝ => x) (v := fun _ => v) (c := fun _ => t)
      contDiff_id contDiff_const contDiff_const).differentiable (by simp) ε).hasDerivAt
  -- the function grows along the pushes
  set φ := fun ε v t => fderiv ℝ (surfaceFun w) (G ε v t) (D ε v t) with hφ
  have hφd : ∀ ε v t, HasDerivAt (fun x => surfaceFun w (G x v t)) (φ ε v t) ε := fun ε v t =>
    ((contDiff_surfaceFun w).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt ε (hGd ε v t)
  have hφ0 : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, 0 < φ 0 v t := fun v hv t => by
    obtain ⟨d₁, hd₁, h₁⟩ := exists_deriv_rise_pos C b t
    obtain ⟨d₂, hd₂, h₂⟩ := exists_deriv_push_pos k (w := w) (g.toFun t)
    have hL : HasDerivAt (fun x => C.layerCollar.levelCore b x t)
        (deriv (fun x => C.layerCollar.levelCore b x t) 0) 0 :=
      (((C.layerCollar.contDiff_levelCore b).comp
        (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable (by simp) 0).hasDerivAt
    have hR : HasDerivAt (fun x => handlePoint w k (dotLoop x 0 (g.toFun t)))
        (deriv (fun x => handlePoint w k (dotLoop x 0 (g.toFun t))) 0) 0 :=
      (((contDiff_handlePoint w k).comp (contDiff_dotLoop (a := fun x : ℝ => x)
        (c := fun _ => g.toFun t) contDiff_id contDiff_const contDiff_const)).differentiable
          (by simp) 0).hasDerivAt
    have e := (hGd 0 v t).unique ((hL.const_smul (1 - v)).add (hR.const_smul v))
    have hf := ((contDiff_surfaceFun w).differentiable (by simp) (γ t)).hasFDerivAt
    have e₁ := h₁.unique (hf.comp_hasDerivAt_of_eq (0 : ℝ) hL (hl0 t).symm)
    have e₂ := h₂.unique (hf.comp_hasDerivAt_of_eq (0 : ℝ) hR rfl)
    simp only [hφ, hG0, e, map_add, map_smul, smul_eq_mul, ← e₁, ← e₂]
    rcases hv.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · linarith [mul_pos h hd₂, mul_nonneg (sub_nonneg.2 hv.2) hd₁.le]
  have hzero : ∀ t, surfaceFun w (γ t) = 0 := fun t => by
    rw [← hl0, LayerCollar.levelCore_apply]
    show surfaceFun w (C.toFun _) = 0
    rw [C.apply_zero]
    exact RegularFunction.toFun_incl (f := surfaceFunction w) _
  have hγd : ∀ t, HasDerivAt γ (fderiv ℝ (handlePoint w k) (q₀ t)
      (deriv g.toFun t • deriv (dotLoop 0 0) (g.toFun t))) t := fun t =>
    ((contDiff_handlePoint w k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_dotLoop 0 0 (g.toFun t)).scomp t (g.differentiable t).hasDerivAt)
  have hkill : ∀ t, fderiv ℝ (surfaceFun w) (γ t) (deriv γ t) = 0 := fun t =>
    (((contDiff_surfaceFun w).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hγd t).differentiableAt.hasDerivAt).unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (.of_forall hzero))
  have hγne : ∀ t, deriv γ t ≠ 0 := fun t h => by
    have e := (hγd t).deriv.symm.trans h
    have := (injective_fderiv_handlePoint_of_mem w k (hbox t)) (e.trans (map_zero _).symm)
    exact deriv_dotLoop_ne_zero le_rfl 0 _ ((smul_eq_zero.1 this).resolve_left (g.deriv_pos t).ne')
  have hind : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, LinearIndependent ℝ ![deriv γ t, D 0 v t] :=
    fun v hv t => (LinearIndependent.pair_iff' (hγne t)).2 fun c hc => (hφ0 v hv t).ne' (by
      show fderiv ℝ (surfaceFun w) (G 0 v t) (D 0 v t) = 0
      rw [hG0, ← hc, map_smul, hkill, smul_zero])
  -- the sign of the direction across against the rim
  set a := fun t => (fderiv ℝ (handleCoords w k) (γ t) (C.layerCollar.across b 0 t)).1 with ha
  have hdx : ∀ t, fderiv ℝ (handleCoords w k) (γ t)
      (fderiv ℝ (handlePoint w k) (q₀ t) (1, 0, 0)) = (1, 0, 0) := fun t =>
    fderiv_handleCoords_fderiv k (hbox t) _
  have hdt : ∀ t, (fderiv ℝ (handleCoords w k) (γ t) (deriv γ t)).1 = 0 := fun t => by
    rw [(hγd t).deriv, fderiv_handleCoords_fderiv k (hbox t)]
    have h1 := (hasDerivAt_components (hasDerivAt_dotLoop 0 0 (g.toFun t))).1
    have h2 := h1.unique ((hasDerivAt_const (g.toFun t) (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun s => by show (dotLoop 0 0 s).1 = 0; rw [dotLoop_zero]))
    simp [h2]
  have hne : ∀ t, a t ≠ 0 := fun t h0 => by
    refine fderiv_surfaceFun_ne_zero w (γ t) (hzero t) ?_
    have hli : LinearIndependent ℝ ![deriv γ t, C.layerCollar.across b 0 t,
        fderiv ℝ (handlePoint w k) (q₀ t) (1, 0, 0)] := by
      refine Fintype.linearIndependent_iff.2 fun c hc => ?_
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc
      have h2 : c 2 = 0 := by
        have := congrArg (fun x => (fderiv ℝ (handleCoords w k) (γ t) x).1) hc
        simpa [hdt t, hdx t, show (fderiv ℝ (handleCoords w k) (γ t)
          (C.layerCollar.across b 0 t)).1 = 0 from h0] using this
      rw [h2, zero_smul, add_zero] at hc
      have hA : LinearIndependent ℝ ![deriv γ t, C.layerCollar.across b 0 t] := by
        rw [show γ = C.layerCollar.levelCore b 0 from funext fun s => (hl0 s).symm]
        exact (LinearIndependent.pair_iff' (C.layerCollar.deriv_thickBand_ne_zero b 0 t)).2
          fun r hr => (isFraming_across C.layerCollar b 0).ne_smul_deriv t r hr.symm
      obtain ⟨h0', h1'⟩ := LinearIndependent.pair_iff.1 hA _ _ hc
      intro i
      fin_cases i
      exacts [h0', h1', h2]
    refine ContinuousLinearMap.ext fun N => ?_
    have hN : N ∈ Submodule.span ℝ (range ![deriv γ t, C.layerCollar.across b 0 t,
        fderiv ℝ (handlePoint w k) (q₀ t) (1, 0, 0)]) := by
      rw [hli.span_eq_top_of_card_eq_finrank (by simp)]
      exact Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hN
    have hA : fderiv ℝ (surfaceFun w) (γ t) (C.layerCollar.across b 0 t) = 0 :=
      hl0 t ▸ fderiv_thickBand_kills C b t 0 1
    have hX : fderiv ℝ (surfaceFun w) (γ t)
        (fderiv ℝ (handlePoint w k) (q₀ t) (1, 0, 0)) = 0 := by
      have e : q₀ t = (0, (q₀ t).2.1, (q₀ t).2.2) := by rw [hq₀]; simp only [dotLoop_zero]
      have hb := hbox t
      show fderiv ℝ (surfaceFun w) (handlePoint w k (q₀ t)) _ = 0
      rw [e] at hb ⊢
      have := abs_le_of_mem_handleBox hb
      exact fderiv_surfaceFun_along k ⟨by linarith [this.1, abs_nonneg ((0 : ℝ))], this.2⟩
    simp [Fin.sum_univ_three, hkill t, hA, hX]
  have hcont : Continuous a := by
    have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγd t).continuousAt
    have h1 : Continuous fun t => fderiv ℝ (handleCoords w k) (γ t) :=
      continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := fderiv ℝ (handleCoords w k))
        ((contDiffAt_handleCoords w k (handleCoords_handlePoint_of_mem w k
          (hbox t)).1).continuousAt_fderiv (by simp)) hγc.continuousAt
    exact (h1.clm_apply (isFraming_across C.layerCollar b 0).smooth.continuous).fst
  obtain ⟨σ, hσ, hσa⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t, 0 < a t * σ := by
    rcases (hne 0).lt_or_gt with h | h
    · refine ⟨-1, .inr rfl, fun t => ?_⟩
      by_contra hle
      obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨0, h.le⟩
        ⟨t, by linarith [not_lt.1 hle]⟩
      exact hne x hx
    · refine ⟨1, .inl rfl, fun t => ?_⟩
      by_contra hle
      obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hcont
        ⟨t, by linarith [not_lt.1 hle]⟩ ⟨0, h.le⟩
      exact hne x hx
  have hWind : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t,
      LinearIndependent ℝ ![deriv γ t, pushField k C b g σ 0 v t] := fun v hv t => by
    refine (LinearIndependent.pair_iff' (hγne t)).2 fun c hc => ?_
    have := congrArg (fun x => (fderiv ℝ (handleCoords w k) (γ t) x).1) hc
    simp only [pushField, map_add, map_smul, Prod.fst_add, Prod.smul_fst, hdt t,
      smul_eq_mul] at this
    rw [show fderiv ℝ (handleCoords w k) (γ t)
      (fderiv ℝ (handlePoint w k) (dotLoop 0 0 (g.toFun t)) (1, 0, 0)) = (1, 0, 0) from hdx t]
      at this
    rcases hv.1.eq_or_lt with h | h
    · rw [← h] at this
      simp only [sub_zero, one_mul, zero_mul, add_zero] at this
      exact hne t (this.symm.trans (mul_zero c))
    · have h2 : σ * σ = 1 := by rcases hσ with h' | h' <;> rw [h'] <;> norm_num
      have h3 := mul_nonneg (sub_nonneg.2 hv.2) (hσa t).le
      have h4 : (1 - v) * (a t * σ) + v * (σ * σ) = 0 := by
        linear_combination (-σ) * this
      rw [h2] at h4
      linarith
  -- small pushes
  have hper : ∀ ε v, Periodic (G ε v) 1 := periodic_pushCurve k C b g
  have hder : ∀ q : ℝ × ℝ × ℝ, deriv (G q.1 q.2.1) q.2.2 =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) q (0, 0, 1) := fun q =>
    ((hGs.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq q.2.2
      ((hasDerivAt_const q.2.2 q.1).prodMk ((hasDerivAt_const q.2.2 q.2.1).prodMk
        (hasDerivAt_id' q.2.2))) rfl).deriv
  have hφc : Continuous fun q : ℝ × ℝ × ℝ => φ q.1 q.2.1 q.2.2 := by
    have e : ∀ q : ℝ × ℝ × ℝ, D q.1 q.2.1 q.2.2 =
        fderiv ℝ (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) q (1, 0, 0) := fun q =>
      (hGd q.1 q.2.1 q.2.2).unique
        ((hGs.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq q.1
          ((hasDerivAt_id' q.1).prodMk ((hasDerivAt_const q.1 q.2.1).prodMk
            (hasDerivAt_const q.1 q.2.2))) rfl)
    simp only [hφ, e]
    exact (((contDiff_surfaceFun w).continuous_fderiv (by simp)).comp hGs.continuous).clm_apply
      ((hGs.continuous_fderiv (by simp)).clm_apply continuous_const)
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, 0 < φ ε v t := by
    refine CurveShift.eventually_forall (fun ε v t => ?_) fun v hv t =>
      hφc.continuousAt.eventually (lt_mem_nhds (hφ0 v hv t))
    have e : ∀ x, G x v (t + 1) = G x v t := fun x => hper x v t
    simp only [hφ, hD, e]
  have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, G ε v t ∈ handleWindow w k := by
    refine CurveShift.eventually_forall (fun ε v t => ?_) fun v hv t =>
      hGs.continuous.continuousAt.eventually ((isOpen_handleWindow w k).mem_nhds ?_)
    · simp only [hper ε v t]
    · show G 0 v t ∈ handleWindow w k
      rw [hG0]
      exact handlePoint_mem_handleWindow w k (abs_le_of_mem_handleBox (hbox t))
  have h3 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ Icc (0 : ℝ) 1, ∀ t,
      LinearIndependent ℝ ![deriv (G ε v) t, pushField k C b g σ ε v t] := by
    refine CurveShift.eventually_forall (fun ε v t => ?_) fun v hv t => ?_
    · have e : deriv (G ε v) (t + 1) = deriv (G ε v) t := by
        rw [← deriv_comp_add_const]
        exact congrArg (fun f => deriv f t) (funext (hper ε v))
      simp only [e, periodic_pushField k C b g σ ε v t]
    · have hc : Continuous fun q : ℝ × ℝ × ℝ =>
          ![deriv (G q.1 q.2.1) q.2.2, pushField k C b g σ q.1 q.2.1 q.2.2] :=
        continuous_pi fun j => by
          fin_cases j
          · simp only [hder]
            exact (hGs.continuous_fderiv (by simp)).clm_apply continuous_const
          · exact (contDiff_pushField k C b g σ contDiff_fst contDiff_snd.fst
              contDiff_snd.snd).continuous
      refine hc.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds ?_)
      show LinearIndependent ℝ ![_, _]
      rw [show G 0 v = γ from funext (hG0 v)]
      exact hWind v hv t
  have h4 := (Continuous.tendsto' (show Continuous fun ε : ℝ => (ε, ε) by fun_prop) (0 : ℝ) 0
    (by simp)).eventually (CurveShift.eventually_injective hGs hGd hG0 hper hind fun s t e =>
      C.layerCollar.exists_int_of_levelCore_eq b 0 (by rw [hl0 s, hl0 t, e]))
  refine ⟨σ, hσ, ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and (h3.and h4)))
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε v hv
  have hε' : ∀ x ∈ Icc 0 ε, dist x 0 < δ := fun x hx => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt hε.2
  obtain ⟨-, hw', hi, hinj⟩ := hball (hε' ε (right_mem_Icc.2 hε.1.le))
  refine ⟨fun t => ⟨?_, hw' v hv t, hi v hv t⟩, fun s t e => (hinj v hv s t e).2⟩
  have hmono : StrictMonoOn (fun x => surfaceFun w (G x v t)) (Icc 0 ε) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_iff_continuousAt.2 fun x => (hφd x v t).continuousAt).continuousOn fun x hx => by
        rw [interior_Icc] at hx
        rw [(hφd x v t).deriv]
        exact (hball (hε' x (Ioo_subset_Icc_self hx))).1 v hv t
  have := hmono (left_mem_Icc.2 hε.1.le) (right_mem_Icc.2 hε.1.le) hε.1
  simpa only [hG0, hzero] using this

end collar

end HandleCalculus.Flat

end
