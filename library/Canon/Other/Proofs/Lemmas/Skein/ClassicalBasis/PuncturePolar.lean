import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Coords
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Curves
import Canon.Other.Proofs.Lemmas.Skein.MarkedStrands.Window
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Polar coordinates about a puncture

A puncture chart is a smooth injective immersion of the plane in a marked surface that takes the
origin, and nothing else, to a marked point. It gives plane coordinates about the puncture and,
read in polar coordinates, the circles and rays about it.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The point of the plane with the given polar coordinates. -/
def polarPlane (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (r * cos θ) (r * sin θ)

@[simp] lemma polarPlane_zero (θ : ℝ) : polarPlane 0 θ = 0 := by
  ext i; fin_cases i <;> simp [polarPlane, planePoint]

@[simp] lemma norm_polarPlane (r θ : ℝ) : ‖polarPlane r θ‖ = |r| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, ← Real.sqrt_sq_eq_abs]
  simp only [polarPlane, planePoint, Real.norm_eq_abs, sq_abs]
  congr 1
  simp
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ

lemma smul_polarPlane (c r θ : ℝ) : c • polarPlane r θ = polarPlane (c * r) θ := by
  ext i; fin_cases i <;> simp [polarPlane, planePoint] <;> ring

lemma polarPlane_add_int_mul (r θ : ℝ) (k : ℤ) :
    polarPlane r (θ + k * (2 * π)) = polarPlane r θ := by
  simp [polarPlane, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- Polar coordinates with positive radius are unique up to whole turns. -/
lemma polarPlane_eq_iff {r r' θ θ' : ℝ} (hr : 0 < r) (hr' : 0 ≤ r') :
    polarPlane r θ = polarPlane r' θ' ↔ r = r' ∧ ∃ k : ℤ, θ' = θ + k * (2 * π) := by
  refine ⟨fun h => ?_, ?_⟩
  · have hn := congrArg (‖·‖) h
    simp only [norm_polarPlane, abs_of_pos hr, abs_of_nonneg hr'] at hn
    subst hn
    refine ⟨rfl, ?_⟩
    have hc := congrArg (fun v => v 0) h
    have hs := congrArg (fun v => v 1) h
    simp [polarPlane, planePoint, hr.ne'] at hc hs
    have ha : (θ' : Real.Angle) = θ := Real.Angle.cos_sin_inj hc.symm hs.symm
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
    exact ⟨k, by linarith⟩
  · rintro ⟨rfl, k, rfl⟩
    rw [polarPlane_add_int_mul]

lemma exists_eq_polarPlane (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ θ ∈ Ioc (-π) π, z = polarPlane ‖z‖ θ := by
  set w : ℂ := ⟨z 0, z 1⟩
  have hn : ‖w‖ = ‖z‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [w]
  refine ⟨w.arg, Complex.arg_mem_Ioc w, ?_⟩
  ext i
  rw [← hn]
  fin_cases i
  · simp [polarPlane, planePoint, w]
  · simp [polarPlane, planePoint, w]

lemma contDiff_polarPlane {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {r θ : X → ℝ}
    (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun x => polarPlane (r x) (θ x) :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_planePoint
    (hr.mul (contDiff_cos.comp hθ)).contDiffAt (hr.mul (contDiff_sin.comp hθ)).contDiffAt

lemma hasDerivWithinAt_polarPlane {r θ : ℝ → ℝ} {r' θ' t : ℝ} {s : Set ℝ}
    (hr : HasDerivWithinAt r r' s t) (hθ : HasDerivWithinAt θ θ' s t) :
    HasDerivWithinAt (fun x => polarPlane (r x) (θ x))
      (polarPlane r' (θ t) + polarPlane (r t * θ') (θ t + π / 2)) s t := by
  have h : HasDerivWithinAt (fun x i => ![r x * cos (θ x), r x * sin (θ x)] i)
      ![r' * cos (θ t) + r t * (-sin (θ t) * θ'), r' * sin (θ t) + r t * (cos (θ t) * θ')] s t :=
    hasDerivWithinAt_pi.2 fun i => by
      fin_cases i
      exacts [hr.mul hθ.cos, hr.mul hθ.sin]
  have h' := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivWithinAt t h
  refine h'.congr_deriv ?_
  ext i; fin_cases i <;> simp [polarPlane, planePoint, cos_add_pi_div_two, sin_add_pi_div_two] <;>
    ring

lemma polarPlane_velocity_ne_zero {a b θ : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    polarPlane a θ + polarPlane b (θ + π / 2) ≠ 0 := by
  intro e
  have hc := congrArg (fun v => v 0) e
  have hs := congrArg (fun v => v 1) e
  simp [polarPlane, planePoint, cos_add_pi_div_two, sin_add_pi_div_two] at hc hs
  have ha : a = 0 := by linear_combination cos θ * hc + sin θ * hs - a * sin_sq_add_cos_sq θ
  have hb : b = 0 := by linear_combination -sin θ * hc + cos θ * hs - b * sin_sq_add_cos_sq θ
  exact h.elim (· ha) (· hb)

variable (S) in
/-- A smooth injective immersion of the plane in which the origin is the only marked point. -/
structure PunctureChart where
  /-- The immersion. -/
  toFun : EuclideanSpace ℝ (Fin 2) → S.carrier
  contMDiff : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ toFun
  injective : Function.Injective toFun
  injective_mfderiv : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) toFun z)
  zero_mem_marked : toFun 0 ∈ S.marked
  range_inter_marked : range toFun ∩ S.marked = {toFun 0}

namespace PunctureChart

variable (Q : PunctureChart S)

lemma surjective_mfderiv (z : EuclideanSpace ℝ (Fin 2)) :
    Function.Surjective (mfderiv (𝓡 2) (𝓡∂ 2) Q.toFun z) :=
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (mfderiv (𝓡 2) (𝓡∂ 2) Q.toFun z).toLinearMap
  (LinearMap.injective_iff_surjective (f := A)).1 (Q.injective_mfderiv z)

lemma isInteriorPoint (z : EuclideanSpace ℝ (Fin 2)) : (𝓡∂ 2).IsInteriorPoint (Q.toFun z) :=
  ((Q.contMDiff z).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (Q.surjective_mfderiv z) BoundarylessManifold.isInteriorPoint

lemma isOpenMap : IsOpenMap Q.toFun :=
  isOpenMap_of_bijective_mfderiv (Q.contMDiff.of_le (by simp))
    fun z => ⟨Q.injective_mfderiv z, Q.surjective_mfderiv z⟩

lemma notMem_marked {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) : Q.toFun z ∉ S.marked :=
  fun h => hz (Q.injective (Q.range_inter_marked.le ⟨mem_range_self z, h⟩))

lemma contMDiffAt_invFun (z : EuclideanSpace ℝ (Fin 2)) :
    ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ (Function.invFun Q.toFun) (Q.toFun z) := by
  set κ := extChartAt (𝓡∂ 2) (Q.toFun z)
  set g := κ ∘ Q.toFun
  have hg : ContDiffAt ℝ ∞ g z :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt).comp z (Q.contMDiff z))
  have hd : fderiv ℝ g z = mfderiv (𝓡 2) (𝓡∂ 2) Q.toFun z := by
    rw [((Q.contMDiff z).mdifferentiableAt (by simp)).mfderiv]
    simp [g, κ, writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofBijective (fderiv ℝ g z).toLinearMap
      (by rw [hd]; exact ⟨Q.injective_mfderiv z, Q.surjective_mfderiv z⟩)).toContinuousLinearEquiv
  have hL : HasFDerivAt g (L : _ →L[ℝ] _) z := (hg.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hi : ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ (ContDiffAt.localInverse hg hL hn ∘ κ) (Q.toFun z) :=
    (ContDiffAt.to_localInverse hg hL hn).contMDiffAt.comp (Q.toFun z) contMDiffAt_extChartAt
  refine hi.congr_of_eventuallyEq ?_
  have hev := (ContDiffAt.hasStrictFDerivAt' hg hL hn).eventually_left_inverse
  filter_upwards [Q.isOpenMap.image_mem_nhds hev] with x hx
  obtain ⟨w, hw, rfl⟩ := hx
  rw [Function.leftInverse_invFun Q.injective w]
  exact hw.symm

/-- The chart as plane coordinates. -/
def coords : PlaneCoords S where
  toFun := Function.invFun Q.toFun
  invFun := Q.toFun
  source := range Q.toFun
  target := univ
  map_source' _ _ := trivial
  map_target' z _ := mem_range_self z
  left_inv' _ := fun ⟨z, hz⟩ => by rw [← hz, Function.leftInverse_invFun Q.injective z]
  right_inv' z _ := Function.leftInverse_invFun Q.injective z
  open_source := Q.isOpenMap.isOpen_range
  contMDiffOn_toFun := fun _ ⟨z, hz⟩ => hz ▸ (Q.contMDiffAt_invFun z).contMDiffWithinAt
  contMDiffOn_invFun := Q.contMDiff.contMDiffOn

@[simp] lemma coords_toFun (z : EuclideanSpace ℝ (Fin 2)) : Q.coords (Q.toFun z) = z :=
  Function.leftInverse_invFun Q.injective z

/-- The point with the given polar coordinates about the puncture. -/
def polar (r θ : ℝ) : S.carrier := Q.toFun (polarPlane r θ)

@[simp] lemma polar_zero (θ : ℝ) : Q.polar 0 θ = Q.toFun 0 := by simp [polar]

lemma polar_notMem_marked {r : ℝ} (hr : r ≠ 0) (θ : ℝ) : Q.polar r θ ∉ S.marked :=
  Q.notMem_marked fun h => hr (by simpa using congrArg (‖·‖) h)

lemma polar_eq_iff {r r' θ θ' : ℝ} (hr : 0 < r) (hr' : 0 ≤ r') :
    Q.polar r θ = Q.polar r' θ' ↔ r = r' ∧ ∃ k : ℤ, θ' = θ + k * (2 * π) := by
  rw [polar, polar, Q.injective.eq_iff, polarPlane_eq_iff hr hr']

lemma polar_mem_closedBall {r R : ℝ} (θ : ℝ) (hr : r ∈ Icc 0 R) :
    Q.polar r θ ∈ Q.toFun '' Metric.closedBall 0 R :=
  mem_image_of_mem _ (by simpa [abs_of_nonneg hr.1] using hr.2)

lemma polar_mem_sphere {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    Q.polar r θ ∈ Q.toFun '' Metric.sphere 0 r :=
  mem_image_of_mem _ (by simp [abs_of_nonneg hr])

end PunctureChart

end Canon.MarkedSurface

end
