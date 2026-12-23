/-
A homeomorphism reversing orientation at a fixed point turns small circles round.
-/
import Canon.Lemmas.Surface.PointPush.Basic
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.PlaneDegree
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer.Peripheral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Reversed circles

Let a homeomorphism fix the centre of an embedded plane, reverse orientation there and act as an
inner automorphism off the centre.  Then a small circle round the centre goes to a conjugate of
its own inverse, so its class has square one in every commutative image.

## Main results

* `FundamentalGroup.mulEquivOfPath_map_circle_inv`: a reversed circle gives the inverse class.
* `Surface.exists_sq_circle_eq_one_of_reflection`: the square of the circle dies.
-/

open Set Filter Topology Metric Function
open scoped unitInterval
open FundamentalGroup (fundamentalGroupMulEquivOfPath map fromPath)

noncomputable section

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- The loop given by a reversed circle is the inverse class. -/
theorem mulEquivOfPath_map_circle_inv {a b : C(Circle, X)} (h : ∀ z, a z = b z⁻¹)
    (hab : a 1 = b 1) :
    fundamentalGroupMulEquivOfPath ((Path.refl (b 1)).cast hab rfl)
        (map a 1 (Circle.powerLoopHom (Multiplicative.ofAdd 1))) =
      (map b 1 (Circle.powerLoopHom (Multiplicative.ofAdd 1)))⁻¹ := by
  have key : ∀ (x y : X) (e : x = y) (p : Path x x),
      fundamentalGroupMulEquivOfPath ((Path.refl y).cast e rfl)
        (fromPath (Path.Homotopic.Quotient.mk p)) =
          fromPath (Path.Homotopic.Quotient.mk (p.cast e.symm e.symm)) := by
    rintro x _ rfl p
    exact fundamentalGroupMulEquivOfPath_refl _
  refine (key _ _ hab ((Circle.powerLoop 1).map a.continuous)).trans ?_
  show _ = fromPath (Path.Homotopic.Quotient.mk ((Circle.powerLoop 1).map b.continuous).symm)
  refine fromPath_mk_eq_iff.2 ?_
  rw [show ((Circle.powerLoop 1).map a.continuous).cast hab.symm hab.symm =
    ((Circle.powerLoop 1).map b.continuous).symm from ?_]
  ext t
  show a (Circle.exp (2 * Real.pi * ((1 : ℤ) : ℝ) * t)) =
    b (Circle.exp (2 * Real.pi * ((1 : ℤ) : ℝ) * (σ t : I)))
  rw [h, ← Circle.exp_neg, unitInterval.coe_symm_eq]
  refine congrArg b ?_
  have h2 : 2 * Real.pi * ((1 : ℤ) : ℝ) * (1 - (t : ℝ)) =
      -(2 * Real.pi * ((1 : ℤ) : ℝ) * t) + 2 * Real.pi := by push_cast; ring
  rw [h2, Circle.exp_add_two_pi]

/-- In a commutative fundamental group the transport does not depend on the path. -/
theorem mulEquivOfPath_eq_of_commute {x y : X}
    (hcomm : ∀ a b : FundamentalGroup X y, a * b = b * a) (p q : Path x y)
    (a : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath p a = fundamentalGroupMulEquivOfPath q a := by
  have h := fundamentalGroupMulEquivOfPath_loop (p.symm.trans q)
  have h' := h (fundamentalGroupMulEquivOfPath p a)
  rw [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_symm_apply,
    MulAut.conj_apply, hcomm, inv_mul_cancel_left] at h'
  exact h'.symm

end FundamentalGroup

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In the plane the reflection carries the standard circle to the reversed one, up to homotopy off
the origin. -/
theorem homotopic_reflection_circle {r : ℝ} (hr : 0 < r)
    (a b : C(Circle, {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}))
    (ha : ∀ z, (a z).1 = Canon.coordReflection 2 (r • circlePlane z))
    (hb : ∀ z, (b z).1 = r • circlePlane z⁻¹) : a.Homotopic b := by
  have hne : ∀ (t : I) (z : Circle),
      r • circlePlane (Circle.exp (Real.pi * (1 - (t : ℝ))) * z⁻¹) ≠ 0 := fun t z h0 => by
    have := congrArg norm h0
    rw [norm_smul, norm_circlePlane, norm_zero, mul_one, norm_eq_zero] at this
    exact hr.ne' this
  refine ⟨{
    toFun := fun q => ⟨r • circlePlane (Circle.exp (Real.pi * (1 - (q.1 : ℝ))) * q.2⁻¹),
      hne q.1 q.2⟩
    continuous_toFun :=
      ((continuous_circlePlane.comp (by fun_prop)).const_smul r).subtype_mk _
    map_zero_left := fun z => Subtype.ext ?_
    map_one_left := fun z => Subtype.ext ?_ }⟩
  · rw [ha, map_smul]
    refine congrArg (r • ·) (PiLp.ext fun i => ?_)
    rw [Canon.coordReflection_apply]
    fin_cases i <;> simp [circlePlane]
  · rw [hb]
    simp

/-- A homeomorphism which fixes the centre of an embedded plane, reverses orientation there and
acts off the centre as an inner automorphism kills the square of small circles in every
commutative image. -/
theorem exists_sq_circle_eq_one_of_reflection {e : EuclideanSpace ℝ (Fin 2) → X}
    (he : IsOpenEmbedding e) {f : X ≃ₜ X} (hp : f (e 0) = e 0)
    (hor : Canon.IsOrientationPreservingAt (Canon.coordReflection 2 ∘
      fun v => (he.toOpenPartialHomeomorph e).symm (f (e v))) 0)
    {f' : ↥({e 0}ᶜ : Set X) ≃ₜ ↥({e 0}ᶜ : Set X)} (hf' : ∀ z, (f' z : X) = f z)
    (hinner : ∀ x, f'.Induces (MonoidHom.id (FundamentalGroup ↥({e 0}ᶜ : Set X) x)) 1)
    (k : C(↥({e 0}ᶜ : Set X), Y))
    (hcomm : ∀ (y : Y) (a b : FundamentalGroup Y y), a * b = b * a) :
    ∃ (r : ℝ) (hr : 0 < r),
      map (k.comp (circleAround he hr)) 1 (Circle.powerLoopHom (Multiplicative.ofAdd 1)) *
        map (k.comp (circleAround he hr)) 1 (Circle.powerLoopHom (Multiplicative.ofAdd 1)) = 1 := by
  set E := he.toOpenPartialHomeomorph e
  obtain ⟨ρ, hρ, hρE⟩ := Metric.mem_nhds_iff.1 (((f.continuous.comp he.continuous).continuousAt
    (x := 0)).preimage_mem_nhds (he.isOpen_range.mem_nhds ⟨0, show e 0 = f (e 0) from hp.symm⟩))
  obtain ⟨r, ⟨F, hF, hFh⟩, hr, hrρ⟩ := (hor.and (Ioo_mem_nhdsGT hρ)).exists
  refine ⟨r, hr, ?_⟩
  have hE0 : E.symm (f (e 0)) = 0 := by
    rw [hp]
    exact he.toOpenPartialHomeomorph_left_inv _
  have heE : ∀ v, ‖v‖ < ρ → e (E.symm (f (e v))) = f (e v) := fun v hv => by
    obtain ⟨w, hw⟩ := hρE (mem_ball_zero_iff.2 hv)
    rw [show f (e v) = e w from hw.symm]
    exact congrArg e (he.toOpenPartialHomeomorph_left_inv _)
  let P := {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}
  let u : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun z => ⟨circlePlane z, mem_sphere_zero_iff_norm.2 (norm_circlePlane z)⟩,
      continuous_circlePlane.subtype_mk _⟩
  let R : C(P, P) := ⟨Subtype.map (Canon.coordReflection 2)
    fun v hv h => hv ((Canon.coordReflection 2).map_eq_zero_iff.1 h),
    ((Canon.coordReflection 2).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let s : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, P) :=
    ⟨fun w => ⟨r • (w : EuclideanSpace ℝ (Fin 2)),
      smul_ne_zero hr.ne' (ne_of_mem_sphere w.2 one_ne_zero)⟩, by fun_prop⟩
  let rev : C(Circle, Circle) := ⟨fun z => z⁻¹, continuous_inv⟩
  have hs : (Canon.sphereToPunctured 2).Homotopic s := by
    refine Canon.homotopic_of_family
      (fun t w => AffineMap.lineMap (1 : ℝ) r t • (w : EuclideanSpace ℝ (Fin 2))) (by fun_prop)
      (fun t w => smul_ne_zero ?_ (ne_of_mem_sphere w.2 one_ne_zero))
      (fun w => by simp [Canon.sphereToPunctured]) fun w => by simp [s]
    rw [AffineMap.lineMap_apply_ring']
    nlinarith [t.2.1, t.2.2, hr, mul_nonneg t.2.1 hr.le]
  obtain ⟨H⟩ : (R.comp (F.comp u)).Homotopic ((s.comp u).comp rev) :=
    ((ContinuousMap.Homotopic.refl R).comp
      ((hFh.trans hs).comp (ContinuousMap.Homotopic.refl u))).trans
      (homotopic_reflection_circle hr _ _ (fun z => rfl) fun z => rfl)
  let j : C(P, ↥({e 0}ᶜ : Set X)) :=
    ⟨fun v => ⟨e v, fun h => v.2 (he.injective h)⟩,
      (he.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let c := j.comp (s.comp u)
  have hc : circleAround he hr = c := rfl
  rw [hc]
  set γ := map c 1 (Circle.powerLoopHom (Multiplicative.ofAdd 1))
  have hru : ∀ z, ‖r • circlePlane z‖ < ρ := fun z => by
    rw [norm_smul, norm_circlePlane, mul_one, Real.norm_of_nonneg hr.le]
    exact hrρ
  have hRR : ∀ v, Canon.coordReflection 2 (Canon.coordReflection 2 v) = v := fun v =>
    PiLp.ext fun i => by
      rw [Canon.coordReflection_apply, Canon.coordReflection_apply]
      split_ifs <;> simp
  have hRF : ∀ z, ((R.comp (F.comp u)) z).1 = E.symm (f (e (r • circlePlane z))) := fun z => by
    show Canon.coordReflection 2 (F (u z)).1 = _
    rw [hF]
    simp only [zero_add, u, ContinuousMap.coe_mk, comp_apply]
    rw [show E.symm (f (e 0)) = 0 from hE0, map_zero, sub_zero, hRR]
  let fc : C(↥({e 0}ᶜ : Set X), ↥({e 0}ᶜ : Set X)) := f'
  have himage : fc.comp c = j.comp (R.comp (F.comp u)) :=
    ContinuousMap.ext fun z => Subtype.ext ((hf' _).trans (by
      show f (e (r • circlePlane z)) = e ((R.comp (F.comp u)) z).1
      rw [hRF, heE _ (hru z)]))
  have hrev1 : ((s.comp u).comp rev) 1 = (s.comp u) 1 := by
    show (s.comp u) ((1 : Circle)⁻¹) = _
    rw [inv_one]
  let k₀ : Path (f' (c 1)) (c 1) :=
    (((H.evalAt 1).map j.continuous).cast (DFunLike.congr_fun himage 1) rfl).trans
      ((Path.refl (c 1)).cast (congrArg j hrev1) rfl)
  have hk : fundamentalGroupMulEquivOfPath k₀ (map fc (c 1) γ) = γ⁻¹ := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
    refine (congrArg (fundamentalGroupMulEquivOfPath _) ?_).trans
      (FundamentalGroup.mulEquivOfPath_map_circle_inv (a := j.comp ((s.comp u).comp rev)) (b := c)
        (fun _ => rfl) (congrArg j hrev1))
    refine (congrArg (fundamentalGroupMulEquivOfPath _)
      (FundamentalGroup.map_comp_apply fc c 1 _).symm).trans ?_
    refine (FundamentalGroup.mulEquivOfPath_map_congr himage ((H.evalAt 1).map j.continuous)
      (DFunLike.congr_fun himage 1) _).trans ?_
    refine (congrArg (fundamentalGroupMulEquivOfPath _)
      (FundamentalGroup.map_comp_apply j (R.comp (F.comp u)) 1 _)).trans ?_
    refine (FundamentalGroup.map_fundamentalGroupMulEquivOfPath j (H.evalAt 1) _).symm.trans ?_
    rw [← FundamentalGroup.map_eq_mulEquivOfPath_evalAt H 1]
    exact (FundamentalGroup.map_comp_apply j ((s.comp u).comp rev) 1 _).symm
  obtain ⟨q, hq⟩ := hinner (c 1)
  have h1 := congrArg (map k (c 1)) (hq γ)
  have h2 := congrArg (map k (c 1)) hk
  simp only [MulAut.one_apply, MonoidHom.id_apply] at h1
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath] at h1 h2
  rw [FundamentalGroup.mulEquivOfPath_eq_of_commute (hcomm _) _ (k₀.map k.continuous)] at h1
  rw [map_inv, ← h1] at h2
  rw [FundamentalGroup.map_comp_apply k c 1]
  exact mul_eq_one_iff_eq_inv.2 h2

end Surface
