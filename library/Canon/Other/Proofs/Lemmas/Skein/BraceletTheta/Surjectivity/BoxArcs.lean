import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Surjectivity.BoundaryPieces
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.CurveFamilies

/-!
# Small semicircles about the marked points

In each box the semicircle of a given radius about the marked point joins the piece of the
boundary before the point to the piece after it. These arcs form a proper family of curves in the
punctured surface, and small enough ones miss a given compact set of it.

## Main definitions

* `Canon.MarkedSurface.ShiftBoxes.boxArc`

## Main results

* `Canon.MarkedSurface.ShiftBoxes.isProperCurveFamily_boxArc`
* `Canon.MarkedSurface.ShiftBoxes.exists_boxArc_notMem`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff Real

namespace Canon.MarkedSurface.ShiftBoxes

open Skein

variable {S : MarkedSurface} (B : ShiftBoxes S)

/-- The semicircle of radius `ρ` about a marked point, by the angle. -/
def circleCoord (ρ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[ρ * Real.sin (π * t), ρ * Real.cos (π * t)]

lemma contDiff_circleCoord (ρ : ℝ) : ContDiff ℝ ∞ (circleCoord ρ) := by
  refine contDiff_euclidean.2 fun i => ?_
  have h : ContDiff ℝ ∞ fun t : ℝ => π * t := contDiff_const.mul contDiff_id
  fin_cases i
  · simpa [circleCoord] using contDiff_const.mul (Real.contDiff_sin.comp h)
  · simpa [circleCoord] using contDiff_const.mul (Real.contDiff_cos.comp h)

lemma mul_pi_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : π * t ∈ Icc 0 π :=
  ⟨mul_nonneg Real.pi_pos.le ht.1, mul_le_of_le_one_right Real.pi_pos.le ht.2⟩

lemma circleCoord_mem {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 2) (q : S.marked) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : circleCoord ρ t ∈ (B.box q).coord '' (B.box q).nbhd := by
  have h0 := mul_nonneg hρ.1.le (Real.sin_nonneg_of_mem_Icc (mul_pi_mem ht))
  refine (B.box q).mem_image _ (by simpa [circleCoord] using h0) fun i => ?_
  fin_cases i <;> simp only [circleCoord, abs_le] <;> simp <;>
    constructor <;> nlinarith [Real.sin_le_one (π * t), Real.neg_one_le_sin (π * t),
      Real.cos_le_one (π * t), Real.neg_one_le_cos (π * t), hρ.1, hρ.2]

/-- The semicircle of radius `ρ` in the box of a marked point, in the punctured surface. -/
def boxArc {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 2) (q : S.marked) (t : ℝ) : S.punctured :=
  ⟨(B.box q).point (circleCoord ρ (projIcc (0 : ℝ) 1 zero_le_one t)), fun h => by
    obtain ⟨hn, hc⟩ := (B.box q).point_mem (B.circleCoord_mem hρ q (projIcc 0 1 zero_le_one t).2)
    rw [B.eq_of_mem q _ h hn, (B.box q).coord_self] at hc
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hc
    simp [circleCoord, hρ.1.ne'] at h0 h1
    have := Real.sin_sq_add_cos_sq (π * projIcc (0 : ℝ) 1 zero_le_one t)
    rw [h0, h1] at this
    norm_num at this⟩

variable {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 2) (q : S.marked)

lemma boxArc_coe {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (B.boxArc hρ q t : S.carrier) = (B.box q).point (circleCoord ρ t) := by
  simp [boxArc, projIcc_of_mem _ ht]

lemma coord_boxArc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (B.boxArc hρ q t : S.carrier) ∈ (B.box q).nbhd ∧
      (B.box q).coord (B.boxArc hρ q t : S.carrier) = circleCoord ρ t := by
  rw [B.boxArc_coe hρ q ht]
  exact (B.box q).point_mem (B.circleCoord_mem hρ q ht)

lemma boxArc_endParam (b : Bool) :
    (B.boxArc hρ q (endParam b) : S.carrier) = B.tailPath q (bif b then -ρ else ρ) := by
  rw [B.boxArc_coe hρ q (by cases b <;> simp [endParam])]
  show (B.box q).point _ = (B.box q).point _
  congr 1
  cases b <;> ext i <;> fin_cases i <;> simp [circleCoord, endParam]

lemma contMDiffOn_boxArc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (B.boxArc hρ q) (Icc 0 1) := by
  intro t ht
  have h : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun u => (B.boxArc hρ q u : S.carrier))
      (Icc 0 1) t :=
    (((B.box q).contMDiffOn_point _ (B.circleCoord_mem hρ q ht)).comp t
      (contDiff_circleCoord ρ).contMDiff.contMDiffAt.contMDiffWithinAt
      fun u hu => B.circleCoord_mem hρ q hu).congr (fun u hu => B.boxArc_coe hρ q hu)
      (B.boxArc_coe hρ q ht)
  exact (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 h

/-- In the box the velocity of the semicircle is that of the circle. -/
lemma differential_velocity_boxArc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    differential (𝓡∂ 2) (𝓡 2) (B.box q).coord (B.boxArc hρ q t : S.carrier)
      (curveVelocityWithin S true (fun u => (B.boxArc hρ q u : S.carrier)) t) =
    !₂[ρ * (Real.cos (π * t) * π), ρ * (-Real.sin (π * t) * π)] := by
  have hd := (B.box q).hasDerivWithinAt_coord (a := true)
    (c := fun u => (B.boxArc hρ q u : S.carrier))
    ((contMDiff_subtype_val.comp_contMDiffOn (B.contMDiffOn_boxArc hρ q) t
      ht).mdifferentiableWithinAt (by simp))
    (B.coord_boxArc hρ q ht).1
  have hu : UniqueDiffWithinAt ℝ (paramDomain true) t := uniqueDiffOn_paramDomain true t ht
  have hc : ∀ᶠ u in 𝓝[paramDomain true] t,
      (B.box q).coord (B.boxArc hρ q u : S.carrier) = circleCoord ρ u :=
    eventually_mem_nhdsWithin.mono fun u hu => (B.coord_boxArc hρ q hu).2
  have hm : HasDerivAt (fun u : ℝ => π * u) π t := by
    simpa using (hasDerivAt_id t).const_mul π
  have pr : ∀ (j : Fin 2) {d : ℝ}, HasDerivAt (fun u => circleCoord ρ u j) d t →
      differential (𝓡∂ 2) (𝓡 2) (B.box q).coord (B.boxArc hρ q t : S.carrier)
        (curveVelocityWithin S true (fun u => (B.boxArc hρ q u : S.carrier)) t) j = d :=
    fun j d h =>
    hu.eq_deriv _ ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t hd)
      (h.hasDerivWithinAt.congr_of_eventuallyEq (hc.mono fun u e => by simp [e])
        (by simp [(B.coord_boxArc hρ q ht).2]))
  ext j
  fin_cases j
  · refine (pr 0 (d := ρ * (Real.cos (π * t) * π)) ?_).trans (by simp)
    simpa [circleCoord] using ((Real.hasDerivAt_sin _).comp t hm).const_mul ρ
  · refine (pr 1 (d := ρ * (-Real.sin (π * t) * π)) ?_).trans (by simp)
    simpa [circleCoord] using ((Real.hasDerivAt_cos _).comp t hm).const_mul ρ

/-- The semicircles form a proper family of curves. -/
theorem isProperCurveFamily_boxArc :
    IsProperCurveFamily (fun _ : S.marked => true) (B.boxArc hρ) where
  contMDiffOn q := B.contMDiffOn_boxArc hρ q
  periodic q h := absurd h (by simp)
  isInteriorPoint q t ht := by
    have hI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    refine (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2
      (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_)
    obtain ⟨hn, hc⟩ := B.coord_boxArc hρ q hI
    have h0 := ((B.box q).coord_zero_iff _ hn).2 hb
    rw [hc] at h0
    have hs : 0 < Real.sin (π * t) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
      (mul_lt_of_lt_one_right Real.pi_pos ht.2)
    simp [circleCoord, hρ.1.ne', hs.ne'] at h0
  isBoundaryPoint q _ b := by
    refine (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 ?_
    rw [B.boxArc_endParam hρ q b]
    exact B.tailPath_mem_boundary_of_mem q (by
      cases b <;> constructor <;> simp only [Bool.cond_false, Bool.cond_true] <;>
        linarith [hρ.1, hρ.2])
  velocity_ne_zero q t ht := fun h0 => by
    have h := B.differential_velocity_boxArc hρ q (t := t) ht
    rw [h0, map_zero] at h
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp [hρ.1.ne', Real.pi_ne_zero] at e0 e1
    have := Real.sin_sq_add_cos_sq (π * t)
    rw [e0, e1] at this
    norm_num at this
  transverse q _ b := fun h0 => by
    have ht : endParam b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endParam]
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
      (B.differential_velocity_boxArc hρ q ht)
    obtain ⟨hn, hc⟩ := B.coord_boxArc hρ q ht
    have hb : (B.boxArc hρ q (endParam b) : S.carrier) ∈ S.boundary := by
      refine ((B.box q).coord_zero_iff _ hn).1 ?_
      rw [hc]
      cases b <;> simp [circleCoord, endParam]
    rw [((B.box q).differential_zero_iff hn hb _).2 h0] at h
    cases b <;> simp [endParam, hρ.1.ne', Real.pi_ne_zero] at h
  meet p q u hu t ht e := by
    obtain ⟨h1, hc1⟩ := B.coord_boxArc hρ p (t := u) hu
    obtain ⟨h2, hc2⟩ := B.coord_boxArc hρ q (t := t) ht
    rw [e] at h1 hc1
    obtain rfl : p = q := B.eq_of_mem_nbhd h1 h2
    have hcos := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hc1.symm.trans hc2)
    simp [circleCoord, hρ.1.ne'] at hcos
    obtain rfl : u = t := mul_left_cancel₀ Real.pi_ne_zero
      (Real.injOn_cos (mul_pi_mem hu) (mul_pi_mem ht) hcos)
    exact ⟨rfl, ⟨0, by simp⟩, fun _ => rfl⟩

/-- Small semicircles miss a compact set of the punctured surface. -/
theorem exists_boxArc_notMem {K : Set S.punctured} (hK : IsCompact K) :
    ∃ (ρ : ℝ) (hρ : ρ ∈ Ioc (0 : ℝ) 2), ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, B.boxArc hρ q t ∉ K := by
  have hcl : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  have h0 : ∀ q : S.marked, (0 : EuclideanSpace ℝ (Fin 2)) ∈ (B.box q).coord '' (B.box q).nbhd :=
    fun q => ⟨_, (B.box q).mem_nbhd, (B.box q).coord_self⟩
  have hev : ∀ q : S.marked, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ (B.box q).coord '' (B.box q).nbhd →
        dist v 0 ≤ 2 * ρ → (B.box q).point v ∉ Subtype.val '' K := fun q => by
    have hp : (B.box q).point 0 = q := by
      rw [← (B.box q).coord_self, (B.box q).point_coord _ (B.box q).mem_nbhd]
    have hnin : (B.box q).point 0 ∈ (Subtype.val '' K)ᶜ := by
      rw [hp]
      rintro ⟨z, -, hz⟩
      exact z.2 (show (z : S.carrier) ∈ S.marked from hz ▸ q.2)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1
      (((B.box q).contMDiffOn_point.continuousOn _ (h0 q)).preimage_mem_nhdsWithin
        (hcl.isOpen_compl.mem_nhds hnin))
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / 3 by linarith)] with ρ hρ v hv hd
    exact hsub ⟨Metric.mem_ball.2 (by linarith [hρ.2]), hv⟩
  obtain ⟨ρ, hρK, hρ⟩ :=
    ((eventually_all.2 hev).and (Ioc_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num))).exists
  refine ⟨ρ, hρ, fun q t ht hm => hρK q _ (B.circleCoord_mem hρ q ht) ?_
    (B.boxArc_coe hρ q ht ▸ mem_image_of_mem _ hm)⟩
  rw [dist_zero_right]
  refine le_trans (le_of_eq ?_) (show ρ ≤ 2 * ρ by linarith [hρ.1])
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [circleCoord]
  simp [mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, Real.sqrt_sq hρ.1.le]

end Canon.MarkedSurface.ShiftBoxes

end
