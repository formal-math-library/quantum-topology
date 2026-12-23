/-
The map of a knot complement onto the complement of the solid torus of a surgery.
-/
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.LiftCoords
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Filling maps

For a tube of a link, a radial map that moves nothing outside the radius two carries the complement
of the link onto the complement of the solid tori, smoothly and with positive Jacobian.  Followed
by the map of the exterior into the result of a surgery it maps the complement of the link onto
the complement of the new solid tori, a compact set, and small tubes about the link into every
neighbourhood of that set.

## Main definitions

* `WRT.FigureEightAsymptotics.pushRadius`: the profile of the radial map.
* `WRT.FigureEightAsymptotics.tubePush`: the radial map along a tube.

## Main results

* `WRT.FigureEightAsymptotics.det_fderiv_radial`
* `WRT.FigureEightAsymptotics.exists_fillingMap`
* `WRT.FigureEightAsymptotics.exists_forall_lt_t_mem_tube`
-/

noncomputable section

open Set Filter Metric Topology Module
open scoped Manifold ContDiff

namespace WRT.FigureEightAsymptotics

/-- The profile of the push: it moves `0` to `1` and is the identity from `2` on. -/
def pushRadius (r : ℝ) : ℝ := r + Real.exp (1 / 2) * expNegInvGlue (2 - r)

/-- The profile is smooth. -/
theorem contDiff_pushRadius : ContDiff ℝ ∞ pushRadius :=
  contDiff_id.add
    (contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)))

/-- The profile is the identity from `2` on. -/
theorem pushRadius_of_two_le {r : ℝ} (hr : 2 ≤ r) : pushRadius r = r := by
  rw [pushRadius, expNegInvGlue.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- The profile moves `0` to `1`. -/
theorem pushRadius_zero : pushRadius 0 = 1 := by
  rw [pushRadius, expNegInvGlue, if_neg (by norm_num), ← Real.exp_add]
  norm_num

/-- The slope of the profile is positive. -/
theorem deriv_pushRadius_pos (r : ℝ) : 0 < deriv pushRadius r := by
  have h1 := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (2 - r)
  simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
    Polynomial.eval_pow, Polynomial.eval_X] at h1
  have h2 : HasDerivAt pushRadius
      (1 - Real.exp (1 / 2) * (((2 - r)⁻¹) ^ 2 * expNegInvGlue (2 - r))) r := by
    have h3 := (hasDerivAt_id r).add
      ((h1.comp r ((hasDerivAt_id r).const_sub 2)).const_mul (Real.exp (1 / 2)))
    exact h3.congr_deriv (by ring)
  rw [h2.deriv, sub_pos]
  rcases le_or_gt (2 - r) 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]
    simp
  rw [expNegInvGlue, if_neg (not_le.2 h)]
  set u := (2 - r)⁻¹
  have hu : 0 < u := inv_pos.2 h
  rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  have he : 2 < Real.exp (3 / 4) :=
    (Real.log_lt_iff_lt_exp two_pos).1 (lt_trans Real.log_two_lt_d9 (by norm_num))
  have hlt : u < Real.exp (u / 2 - 1 / 4) := by
    rw [show u / 2 - 1 / 4 = (u - 2) / 2 + 3 / 4 by ring, Real.exp_add]
    have h4 := Real.add_one_le_exp ((u - 2) / 2)
    calc u = u / 2 * 2 := by ring
      _ < u / 2 * Real.exp (3 / 4) := by gcongr
      _ ≤ _ := by gcongr; linarith
  have hsq : u ^ 2 < Real.exp (u / 2 - 1 / 4) ^ 2 := pow_lt_pow_left₀ hlt hu.le two_ne_zero
  rw [← Real.exp_nat_mul] at hsq
  calc u ^ 2 * Real.exp (1 / 2 + -u)
      < Real.exp ((2 : ℕ) * (u / 2 - 1 / 4)) * Real.exp (1 / 2 + -u) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; norm_num; ring

/-- The profile is increasing. -/
theorem strictMono_pushRadius : StrictMono pushRadius :=
  strictMono_of_deriv_pos deriv_pushRadius_pos

/-- The profile of a positive radius is more than one. -/
theorem one_lt_pushRadius {r : ℝ} (hr : 0 < r) : 1 < pushRadius r :=
  pushRadius_zero ▸ strictMono_pushRadius hr

/-- Every number above one is the profile of a positive radius. -/
theorem exists_pushRadius_eq {s : ℝ} (hs : 1 < s) : ∃ r, 0 < r ∧ pushRadius r = s := by
  rcases le_or_gt 2 s with h | h
  · exact ⟨s, by linarith, pushRadius_of_two_le h⟩
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 2 by norm_num)
    contDiff_pushRadius.continuous.continuousOn
    (show s ∈ Ioo (pushRadius 0) (pushRadius 2) by
      rw [pushRadius_zero, pushRadius_of_two_le le_rfl]; exact ⟨hs, h⟩)
  exact ⟨r, hr.1, rfl⟩

/-- A radial map with a smooth profile is smooth off the origin. -/
theorem contDiffAt_radial {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (Knot.Tube.radial ρ) w :=
  ((hρ.contDiffAt.comp w (contDiffAt_norm ℝ hw)).div (contDiffAt_norm ℝ hw)
    (norm_ne_zero_iff.2 hw)).smul contDiffAt_id

/-- **The Jacobian of a radial map.** -/
theorem det_fderiv_radial {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {w : ℂ} (hw : w ≠ 0) :
    (fderiv ℝ (Knot.Tube.radial ρ) w).det = ρ ‖w‖ / ‖w‖ * deriv ρ ‖w‖ := by
  have hn := ((contDiffAt_norm ℝ hw).differentiableAt (n := 1) one_ne_zero).hasFDerivAt
  have hr : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  set φ : ℂ →L[ℝ] ℝ :=
    ((deriv ρ ‖w‖ * ‖w‖ - ρ ‖w‖ * 1) / ‖w‖ ^ 2) • fderiv ℝ (fun x : ℂ => ‖x‖) w with hφ
  have hd : HasFDerivAt (Knot.Tube.radial ρ)
      ((ρ ‖w‖ / ‖w‖) • ContinuousLinearMap.id ℝ ℂ + φ.smulRight w) w :=
    (((((hρ.differentiable (by simp)) ‖w‖).hasDerivAt.div (hasDerivAt_id _) hr).comp_hasFDerivAt
      w hn).smul (hasFDerivAt_id w))
  rw [hd.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two]
  have hφw : φ w = deriv ρ ‖w‖ - ρ ‖w‖ / ‖w‖ := by
    rw [hφ, smul_apply,
      DifferentiableAt.fderiv_norm_self hn.differentiableAt, smul_eq_mul]
    field_simp
  have hw' : φ w = w.re * φ 1 + w.im * φ Complex.I := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [map_add, mul_comm (w.im : ℂ), show Complex.I * (w.im : ℂ) = w.im • Complex.I by
      rw [Complex.real_smul, mul_comm], show (w.re : ℂ) = w.re • (1 : ℂ) by simp, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul]
  simp [LinearMap.toMatrix_apply]
  linear_combination (ρ ‖w‖ / ‖w‖) * hφw - (ρ ‖w‖ / ‖w‖) * hw'

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The radial map of a tube with the profile `pushRadius`. -/
def tubePush (T : Knot.Tube L) : M → M := T.push (Knot.Tube.radial pushRadius)

/-- The radial map commutes with the conjugation. -/
theorem discConjIf_radial (ρ : ℝ → ℝ) (c : Bool) (t : ℝ) (w : ℂ) :
    Knot.Tube.discConjIf c (t, Knot.Tube.radial ρ w) =
      (t, Knot.Tube.radial ρ (Knot.Tube.discConjIf c (t, w)).2) := by
  cases c
  · rfl
  · simp [Knot.Tube.discConjIf, Knot.Tube.radial]

/-- A point of the tube off the link has a disc coordinate that is not zero. -/
theorem ne_zero_of_notMem_carrier (T : Knot.Tube L) {i : Fin n} {t : ℝ} {w : ℂ}
    (h : T i (t, w) ∉ L.carrier) : w ≠ 0 := by
  rintro rfl
  exact h (T.core i t ▸ mem_iUnion.2 ⟨i, mem_range_self t⟩)

/-- A point of the tube with disc coordinate not zero is off the link. -/
theorem notMem_carrier_of_ne_zero (T : Knot.Tube L) {i : Fin n} {t : ℝ} {w : ℂ} (hw : w ≠ 0) :
    T i (t, w) ∉ L.carrier := by
  intro hmem
  obtain ⟨j, s, hjs⟩ : ∃ j s, L j s = T i (t, w) := by simpa [Knot.Link.carrier] using hmem
  rw [← T.core j s] at hjs
  exact hw (T.injective hjs).2.1.symm

/-- The push fixes every point that is not over the disc of radius two. -/
theorem tubePush_eq_self (T : Knot.Tube L) {x : M}
    (hx : ∀ i t w, ‖w‖ < 2 → T i (t, w) ≠ x) : tubePush T x = x := by
  by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
    rw [tubePush, T.push_apply, Knot.Tube.radial_of_eq
      (pushRadius_of_two_le (not_lt.1 fun hw => hx i t w hw rfl))]
  · exact T.push_of_forall_ne _ fun i p hp => h ⟨i, p, hp⟩

/-- The push carries the complement of the link off the closed solid tori. -/
theorem tubePush_notMem_closedTube (T : Knot.Tube L) {x : M} (hx : x ∉ L.carrier) :
    tubePush T x ∉ T.closedTube := by
  by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
    have hw := ne_zero_of_notMem_carrier T hx
    have h1 := one_lt_pushRadius (norm_pos_iff.2 hw)
    rw [tubePush, T.push_apply, T.apply_mem_closedTube_iff,
      Knot.Tube.norm_radial hw (zero_le_one.trans h1.le), not_le]
    exact h1
  · rw [tubePush, T.push_of_forall_ne _ fun i p hp => h ⟨i, p, hp⟩]
    intro hx'
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hx'
    exact h ⟨i, p, hp⟩

/-- The push is injective on the complement of the link. -/
theorem injOn_tubePush (T : Knot.Tube L) : InjOn (tubePush T) L.carrierᶜ := by
  intro x hx y hy h
  by_cases hx' : ∃ i, ∃ p : ℝ × ℂ, T i p = x
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := hx'
    by_cases hy' : ∃ j, ∃ p : ℝ × ℂ, T j p = y
    · obtain ⟨j, ⟨s, v⟩, rfl⟩ := hy'
      rw [tubePush, T.push_apply, T.push_apply] at h
      obtain ⟨rfl, h1, k, hk⟩ := T.injective h
      have hw := ne_zero_of_notMem_carrier T hx
      have hv := ne_zero_of_notMem_carrier T hy
      have hn : ‖w‖ = ‖v‖ := strictMono_pushRadius.injective <| by
        have := congrArg (fun z : ℂ => ‖z‖) h1
        simpa only [Knot.Tube.norm_radial hw (zero_le_one.trans
            (one_lt_pushRadius (norm_pos_iff.2 hw)).le),
          Knot.Tube.norm_radial hv (zero_le_one.trans
            (one_lt_pushRadius (norm_pos_iff.2 hv)).le)] using this
      have hpos := zero_lt_one.trans (one_lt_pushRadius (norm_pos_iff.2 hv))
      rw [Knot.Tube.radial, Knot.Tube.radial, hn] at h1
      exact T.apply_eq_iff.2 ⟨rfl, smul_right_injective ℂ
        (div_pos hpos (norm_pos_iff.2 hv)).ne' h1, k, hk⟩
    · rw [tubePush, T.push_apply, T.push_of_forall_ne _ fun i p hp => hy' ⟨i, p, hp⟩] at h
      exact absurd ⟨i, _, h⟩ hy'
  · by_cases hy' : ∃ j, ∃ p : ℝ × ℂ, T j p = y
    · obtain ⟨j, ⟨s, v⟩, rfl⟩ := hy'
      rw [tubePush, T.push_apply, T.push_of_forall_ne _ fun i p hp => hx' ⟨i, p, hp⟩] at h
      exact absurd ⟨j, _, h.symm⟩ hx'
    · rwa [tubePush, T.push_of_forall_ne _ fun i p hp => hx' ⟨i, p, hp⟩,
        T.push_of_forall_ne _ fun i p hp => hy' ⟨i, p, hp⟩] at h

/-- The push maps the complement of the link onto the complement of the closed solid tori. -/
theorem image_tubePush (T : Knot.Tube L) : tubePush T '' L.carrierᶜ = T.closedTubeᶜ := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx => tubePush_notMem_closedTube T hx) ?_
  intro y hy
  by_cases hy' : ∃ j, ∃ p : ℝ × ℂ, T j p = y
  · obtain ⟨j, ⟨s, v⟩, rfl⟩ := hy'
    have hv : 1 < ‖v‖ := not_le.1 fun hle => hy (T.apply_mem_closedTube_iff.2 hle)
    obtain ⟨r, hr, hrv⟩ := exists_pushRadius_eq hv
    have hv0 : 0 < ‖v‖ := by linarith
    have hn : ‖(r / ‖v‖) • v‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hv0.ne']
    refine ⟨T j (s, (r / ‖v‖) • v), notMem_carrier_of_ne_zero T
      (norm_pos_iff.1 (hn.symm ▸ hr)), ?_⟩
    rw [tubePush, T.push_apply, Knot.Tube.radial, hn, hrv, smul_smul,
      div_mul_div_cancel₀ hr.ne', div_self hv0.ne', one_smul]
  · refine ⟨y, fun hc => ?_, T.push_of_forall_ne _ fun i p hp => hy' ⟨i, p, hp⟩⟩
    obtain ⟨j, s, rfl⟩ : ∃ j s, L j s = y := by simpa [Knot.Link.carrier] using hc
    exact hy' ⟨j, _, T.core j s⟩

/-- **The push is smooth and preserves the orientation** on the complement of the link. -/
theorem contMDiffAt_tubePush [T2Space M] [IsManifold (𝓡 3) ∞ M] (T : Knot.Tube L)
    (o : Manifold.Orientation (𝓡 3) M) {x : M} (hx : x ∉ L.carrier) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (tubePush T) x ∧ o.PreservesAt o (tubePush T) x := by
  by_cases h : ∀ i t w, ‖w‖ ≤ 2 → T i (t, w) ≠ x
  · have hC : IsClosed (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) 2)) :=
      (isCompact_iUnion fun i => T.isCompact_image_closedBall i 2).isClosed
    have hev : id =ᶠ[𝓝 x] tubePush T := by
      filter_upwards [hC.isOpen_compl.mem_nhds (show x ∉ _ from fun hmem => by
        obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, h'⟩ := mem_iUnion.1 hmem
        exact h i t w (mem_closedBall_zero_iff.1 hw) h')] with y hy
      refine (tubePush_eq_self T fun i t w hw hty => hy ?_).symm
      exact mem_iUnion.2 ⟨i, (t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw.le⟩, hty⟩
    exact ⟨contMDiffAt_id.congr_of_eventuallyEq hev.symm,
      (Manifold.Orientation.preservesAt_id o x).congr_of_eventuallyEq hev⟩
  push Not at h
  obtain ⟨i, t, w, -, rfl⟩ := h
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves o
  set A := T.conjOn c
  set p := Knot.Tube.discConjIf (c i) (t, w)
  have hp : A i p = T i (t, w) := congrArg (T i) (Knot.Tube.discConjIf_discConjIf (c i) (t, w))
  have hp2 : p.2 ≠ 0 := norm_pos_iff.1 (by
    rw [Knot.Tube.norm_discConjIf_snd]
    exact norm_pos_iff.2 (ne_zero_of_notMem_carrier T hx))
  rw [← hp]
  -- in the coordinates of the conjugated tube the push is the radial map
  set Φ : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, Knot.Tube.radial pushRadius q.2)
  have hcomp : tubePush T ∘ A i = A i ∘ Φ := by
    funext q
    obtain ⟨s, v⟩ := q
    have e : ∀ z, Knot.Tube.discConjIf (c i) (s, z) =
        (s, (Knot.Tube.discConjIf (c i) (s, z)).2) :=
      fun z => Prod.ext (Knot.Tube.discConjIf_fst _ _) rfl
    show tubePush T (T i (Knot.Tube.discConjIf (c i) (s, v))) =
      T i (Knot.Tube.discConjIf (c i) (s, Knot.Tube.radial pushRadius v))
    rw [e v, tubePush, T.push_apply, discConjIf_radial]
  have hΦc : ContDiffAt ℝ ∞ Φ p :=
    contDiffAt_fst.prodMk ((contDiffAt_radial contDiff_pushRadius hp2).comp p contDiffAt_snd)
  have hΦd : fderiv ℝ Φ p = ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ)
      (fderiv ℝ (Knot.Tube.radial pushRadius) p.2) := by
    refine (hasFDerivAt_fst.prodMk ((((contDiffAt_radial contDiff_pushRadius hp2).differentiableAt
      (by simp)).hasFDerivAt).comp p hasFDerivAt_snd)).fderiv.trans ?_
    ext v <;> simp
  have hdet : 0 < (fderiv ℝ Φ p).det := by
    rw [hΦd, ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap]
    simp only [ContinuousLinearMap.coe_id, LinearMap.det_id, one_mul]
    rw [← ContinuousLinearMap.det, det_fderiv_radial contDiff_pushRadius hp2]
    exact mul_pos (div_pos (zero_lt_one.trans (one_lt_pushRadius (norm_pos_iff.2 hp2)))
      (norm_pos_iff.2 hp2)) (deriv_pushRadius_pos _)
  have hAΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (A i ∘ Φ) p :=
    (A.contMDiff_self i _).comp p hΦc.contMDiffAt
  have hsm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (tubePush T) (A i p) :=
    Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (A.contMDiff_self i p)
      (A.mfderiv_self_bijective i p) hAΦ
      (Eventually.of_forall fun q => congrFun hcomp q)
  refine ⟨hsm, Manifold.Orientation.PreservesAt.of_comp_right (hc i p) ?_
    (hsm.mdifferentiableAt (by simp)) ((A.contMDiff_self i p).mdifferentiableAt (by simp))⟩
  rw [hcomp]
  exact Manifold.Orientation.PreservesAt.comp (hc i _)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hdet)
    ((A.contMDiff_self i _).mdifferentiableAt (by simp))
    (hΦc.contMDiffAt.mdifferentiableAt (by simp))

/-- Small punctured discs about the core are pushed into every neighbourhood of the boundary
tori. -/
theorem exists_forall_tubePush_mem (T : Knot.Tube L) {W : Set M}
    (hW : ∀ᶠ x in 𝓝ˢ (⋃ i, T.boundaryTorus i), x ∉ T.closedTube → x ∈ W) :
    ∃ ε > 0, ∀ i t w, w ≠ 0 → ‖w‖ < ε → tubePush T (T i (t, w)) ∈ W := by
  obtain ⟨V, hVo, hbV, hV⟩ := mem_nhdsSet_iff_exists.1 hW
  have hi : ∀ i, ∃ ε > 0, ∀ t w, w ≠ 0 → ‖w‖ < ε → tubePush T (T i (t, w)) ∈ W := fun i => by
    set B := (Icc 0 (2 * Real.pi) ×ˢ {v : ℂ | 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 2}) \ T i ⁻¹' V
    have hBc : IsCompact B := by
      refine IsCompact.of_isClosed_subset
        (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 2)) ?_ fun q hq =>
        ⟨hq.1.1, mem_closedBall_zero_iff.2 hq.1.2.2⟩
      exact (isClosed_Icc.prod ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))).sdiff (hVo.preimage (T.continuous i))
    have h1 : ∀ q ∈ B, 1 < ‖q.2‖ := fun q hq => hq.1.2.1.lt_of_ne fun heq => hq.2
      (hbV (mem_iUnion.2 ⟨i, T.apply_mem_boundaryTorus_iff.2 ⟨rfl, heq.symm⟩⟩))
    obtain ⟨δ, hδ, hBδ⟩ : ∃ δ > 1, ∀ q ∈ B, δ ≤ ‖q.2‖ := by
      rcases B.eq_empty_or_nonempty with hB | hB
      · exact ⟨2, one_lt_two, fun q hq => by simp [hB] at hq⟩
      · obtain ⟨q₀, hq₀, hmin⟩ := hBc.exists_isMinOn hB continuous_snd.norm.continuousOn
        exact ⟨_, h1 q₀ hq₀, fun q hq => hmin hq⟩
    obtain ⟨r, hr, hrδ⟩ := exists_pushRadius_eq (lt_min hδ one_lt_two)
    refine ⟨r, hr, fun t w hw hwr => ?_⟩
    have hn : 1 < pushRadius ‖w‖ := one_lt_pushRadius (norm_pos_iff.2 hw)
    have hlt : pushRadius ‖w‖ < min δ 2 := hrδ ▸ strictMono_pushRadius hwr
    set v := Knot.Tube.radial pushRadius w
    have hv : ‖v‖ = pushRadius ‖w‖ := Knot.Tube.norm_radial hw (by linarith)
    rw [tubePush, T.push_apply]
    set s := toIcoMod Real.two_pi_pos 0 t
    have hst : T i (t, v) = T i (s, v) :=
      T.apply_eq_iff.2 ⟨rfl, rfl, toIcoDiv Real.two_pi_pos 0 t, by
        rw [← zsmul_eq_mul, self_sub_toIcoMod]⟩
    have hs : s ∈ Icc 0 (2 * Real.pi) := by
      have := toIcoMod_mem_Ico Real.two_pi_pos 0 t
      rw [zero_add] at this
      exact ⟨this.1, this.2.le⟩
    rw [hst]
    refine hV (by_contra fun hnV => ?_) (fun hc => ?_)
    · have := hBδ (s, v) ⟨⟨hs, by rw [hv]; exact hn.le,
        by rw [hv]; exact (hlt.trans_le (min_le_right _ _)).le⟩, hnV⟩
      rw [hv] at this
      exact absurd (hlt.trans_le (min_le_left _ _)) (not_lt.2 this)
    · rw [T.apply_mem_closedTube_iff, hv] at hc
      linarith
  choose ε hε hεW using hi
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min ε
    exact ⟨ε i₀, hε i₀, fun i t w hw hwr => hεW i t w hw (hwr.trans_le (hi₀ i))⟩

/-- High in the cusp of a structure on the complement of a link, where a translation of the group
acts, the projection lies in any given small tube about the link. -/
theorem exists_forall_lt_t_mem_tube [T2Space M] [CompactSpace M] (T : Knot.Tube L)
    (S₀ : Hyperbolic.CompleteStructure L.complement) {a : ℂ} (ha : a ≠ 0) {m : S₀.Γ}
    (hm : ∀ p, (m : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) p =
      Hyperbolic.UpperHalfSpace.shift a p) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₁ : ℝ, ∀ q : Hyperbolic.UpperHalfSpace, T₁ < q.t →
      ∃ i t w, w ≠ 0 ∧ ‖w‖ < ε ∧ T i (t, w) = (S₀.proj q : M) := by
  set O : Set M := ⋃ i, T i '' (univ ×ˢ ball (0 : ℂ) ε)
  have hO : IsOpen O := isOpen_iUnion fun i => T.isOpenMap i _ (isOpen_univ.prod isOpen_ball)
  have hsub : Oᶜ ⊆ range ((↑) : L.complement → M) := fun x hx => by
    refine ⟨⟨x, fun hc => hx ?_⟩, rfl⟩
    obtain ⟨i, t, rfl⟩ : ∃ i t, L i t = x := by simpa [Knot.Link.carrier] using hc
    exact mem_iUnion.2 ⟨i, (t, 0), ⟨mem_univ _, mem_ball_self hε⟩, T.core i t⟩
  have hK : IsCompact (((↑) : L.complement → M) ⁻¹' Oᶜ) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hO.isClosed_compl.isCompact hsub
  obtain ⟨T₁, hT₁⟩ := VolumeConjecture.Expansion.exists_forall_lt_t_proj_notMem S₀ ha hm hK
  refine ⟨T₁, fun q hq => ?_⟩
  have h : (S₀.proj q : M) ∈ O := not_not.1 (hT₁ q hq)
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 h
  refine ⟨i, t, w, ?_, mem_ball_zero_iff.1 hw, he⟩
  exact ne_zero_of_notMem_carrier T (he ▸ (S₀.proj q).2)

/-- **The filling map.**  The complement of a link maps onto the complement of the new solid tori
of a surgery, injectively, smoothly and preserving orientation, by the gluing map off the tube of
radius two; small tubes about the link go near the new solid tori. -/
theorem exists_fillingMap {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) 1 N] {o : Manifold.Orientation (𝓡 3) N} (h : Kirby.IsSurgery L N o) :
    ∃ (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N)
      (γ : Fin n → closedBall (0 : ℂ) 1 × Circle → N)
      (ι : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N),
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
      Manifold3.IsDehnSurgeryVia T (fun _ => 0) (fun _ => 1) (fun x : T.exterior => g x) γ ∧
      (∀ x, (∀ i t w, ‖w‖ < 2 → T i (t, w) ≠ x) → ι x = g x) ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ ι L.toLink.carrierᶜ ∧
      (∀ x ∉ L.toLink.carrier, (Manifold.sphereOrientation 3).PreservesAt o ι x) ∧
      InjOn ι L.toLink.carrierᶜ ∧ IsCompact (⋃ i, range (γ i)) ∧
      ι '' L.toLink.carrierᶜ = (⋃ i, range (γ i))ᶜ ∧
      ∀ W, IsOpen W → (⋃ i, range (γ i)) ⊆ W →
        ∃ ε > 0, ∀ i t w, w ≠ 0 → ‖w‖ < ε → ι (T i (t, w)) ∈ W := by
  obtain ⟨T, g, γ, hfr, hsm, hor, hvia⟩ := h.exists_isDehnSurgeryVia
  obtain ⟨-, -, hj, hγ, -, hcov, hint, -, -⟩ := id hvia
  have hext : ∀ x, x ∉ T.closedTube → x ∈ T.exterior := fun x hx hmem =>
    hx (T.closedTube_eq ▸ Or.inl hmem)
  have hmem : ∀ x ∈ L.toLink.carrierᶜ, tubePush T x ∈ T.closedTubeᶜ := fun x hx =>
    tubePush_notMem_closedTube T hx
  have hopen := T.isClosed_closedTube.isOpen_compl
  have hgat : ∀ x ∈ L.toLink.carrierᶜ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g (tubePush T x) :=
    fun x hx => hsm.contMDiffAt (hopen.mem_nhds (hmem x hx))
  refine ⟨T, g, γ, g ∘ tubePush T, hfr, hvia, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx y hy he => ?_, ?_, ?_, fun W hW hQW => ?_⟩
  · rw [Function.comp_apply, tubePush_eq_self T hx]
  · exact ((hgat x hx).comp x
      (contMDiffAt_tubePush T (Manifold.sphereOrientation 3) hx).1).contMDiffWithinAt
  · obtain ⟨hp, hpo⟩ := contMDiffAt_tubePush T (Manifold.sphereOrientation 3) hx
    exact Manifold.Orientation.PreservesAt.comp (hor _ (hmem x hx)) hpo
      ((hgat x hx).mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))
  · exact injOn_tubePush T hx hy (congrArg Subtype.val (hj.injective
      (a₁ := ⟨_, hext _ (hmem x hx)⟩) (a₂ := ⟨_, hext _ (hmem y hy)⟩) he))
  · exact isCompact_iUnion fun i => isCompact_range (hγ i).continuous
  · rw [image_comp, image_tubePush]
    refine Subset.antisymm (image_subset_iff.2 fun x hx hQ => ?_) fun z hz => ?_
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hQ
      obtain ⟨y, hy, hyx⟩ := (hint i).subset ⟨⟨⟨x, hext x hx⟩, rfl⟩, hi⟩
      have e : y.1 = x := congrArg Subtype.val (hj.injective (a₂ := ⟨x, hext x hx⟩) hyx)
      exact hx (T.closedTube_eq ▸ Or.inr (mem_iUnion.2 ⟨i, e ▸ hy⟩))
    · rcases hcov.symm.subset (mem_univ z) with ⟨x, rfl⟩ | hQ
      · refine ⟨x, fun hc => ?_, rfl⟩
        rw [T.closedTube_eq] at hc
        rcases hc with hc | hc
        · exact x.2 hc
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hc
          exact hz (mem_iUnion.2 ⟨i, ((hint i).symm.subset ⟨x, hi, rfl⟩).2⟩)
      · exact absurd hQ hz
  · obtain ⟨U, hU, hUW⟩ := isOpen_induced_iff.1 (hW.preimage hj.continuous)
    refine exists_forall_tubePush_mem T (W := g ⁻¹' W)
      (mem_nhdsSet_iff_exists.2 ⟨U, hU, fun x hx => ?_, fun x hx hxc => ?_⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      have hxe := T.boundaryTorus_subset_exterior i hi
      refine (Set.ext_iff.1 hUW ⟨x, hxe⟩).2 (hQW (mem_iUnion.2 ⟨i, ?_⟩))
      exact ((hint i).symm.subset ⟨⟨x, hxe⟩, hi, rfl⟩).2
    · exact (Set.ext_iff.1 hUW ⟨x, hext x hxc⟩).1 hx

end WRT.FigureEightAsymptotics

end
