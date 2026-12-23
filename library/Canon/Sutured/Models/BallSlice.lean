import Canon.Manifold.Models.ClosedBallFrame
import Canon.Sutured.Models.BallExample
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Horizontal slices of the ball

The product of the closed disc and the line, embedded in the closed 3-ball as its complement of
the two poles: the disc goes to the horizontal slices and the unit circle times the line to the
band of the standard sutured structure.

## Main definitions

* `Sutured.Test.slice`: the embedding.
* `Sutured.Test.sliceMap`: the embedding after an affine change of the line.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold

noncomputable section

namespace Sutured.Test

/-- The point `(x₀, x₁, t) / √(1 + t²)`. -/
def slicePoint (q : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (1 + q.2 ^ 2))⁻¹ • !₂[q.1 0, q.1 1, q.2]

/-- The inverse of `slicePoint` between the horizontal planes at heights `±1`. -/
def sliceBack (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (!₂[u 0 / Real.sqrt (1 - u 2 ^ 2), u 1 / Real.sqrt (1 - u 2 ^ 2)],
    u 2 / Real.sqrt (1 - u 2 ^ 2))

theorem norm_sq_slicePoint (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    ‖slicePoint q‖ ^ 2 = (‖q.1‖ ^ 2 + q.2 ^ 2) / (1 + q.2 ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [slicePoint, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 1 + q.2 ^ 2 by positivity)]
  ring

theorem norm_slicePoint_le {q : EuclideanSpace ℝ (Fin 2) × ℝ} (h : ‖q.1‖ ≤ 1) :
    ‖slicePoint q‖ ≤ 1 := by
  have : ‖slicePoint q‖ ^ 2 ≤ 1 := by
    rw [norm_sq_slicePoint, div_le_one (by positivity)]
    nlinarith [norm_nonneg q.1]
  nlinarith [norm_nonneg (slicePoint q)]

theorem slicePoint_apply_two (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    slicePoint q 2 = q.2 / Real.sqrt (1 + q.2 ^ 2) := by
  simp [slicePoint, div_eq_inv_mul]

theorem sq_slicePoint_two_lt (q : EuclideanSpace ℝ (Fin 2) × ℝ) : slicePoint q 2 ^ 2 < 1 := by
  rw [slicePoint_apply_two, div_pow, Real.sq_sqrt (by positivity), div_lt_one (by positivity)]
  linarith

theorem sliceBack_slicePoint (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    sliceBack (slicePoint q) = q := by
  have hp : (0 : ℝ) < 1 + q.2 ^ 2 := by positivity
  have hs := (Real.sqrt_pos.2 hp).ne'
  have e : Real.sqrt (1 - slicePoint q 2 ^ 2) = (Real.sqrt (1 + q.2 ^ 2))⁻¹ := by
    rw [slicePoint_apply_two, div_pow, Real.sq_sqrt hp.le, one_sub_div hp.ne',
      add_sub_cancel_right, one_div, Real.sqrt_inv]
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i <;> simp [sliceBack, e] <;> simp [slicePoint] <;> field_simp
  · simp [sliceBack, e]
    simp [slicePoint]
    field_simp

theorem slicePoint_sliceBack {u : EuclideanSpace ℝ (Fin 3)} (h : u 2 ^ 2 < 1) :
    slicePoint (sliceBack u) = u := by
  have hp : 0 < 1 - u 2 ^ 2 := by linarith
  have hs := (Real.sqrt_pos.2 hp).ne'
  have e : Real.sqrt (1 + (sliceBack u).2 ^ 2) = (Real.sqrt (1 - u 2 ^ 2))⁻¹ := by
    rw [← Real.sqrt_inv]
    congr 1
    simp only [sliceBack, div_pow, Real.sq_sqrt hp.le]
    field_simp
    ring
  rw [slicePoint, e, inv_inv]
  ext i
  fin_cases i <;> simp [sliceBack] <;> field_simp

theorem norm_sliceBack_le {u : EuclideanSpace ℝ (Fin 3)} (h : u 2 ^ 2 < 1) (hu : ‖u‖ ≤ 1) :
    ‖(sliceBack u).1‖ ≤ 1 := by
  have e := norm_sq_slicePoint (sliceBack u)
  rw [slicePoint_sliceBack h, eq_div_iff (by positivity)] at e
  have h1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have h2 : 0 ≤ (sliceBack u).2 ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg (sliceBack u).1, mul_le_mul_of_nonneg_right h1
    (show (0 : ℝ) ≤ 1 + (sliceBack u).2 ^ 2 by linarith)]

theorem contDiff_slicePoint : ContDiff ℝ ∞ slicePoint := by
  have h1 : ∀ i : Fin 2, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) × ℝ => q.1 i := fun i =>
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).comp contDiff_fst
  refine ContDiff.smul (f := fun q : EuclideanSpace ℝ (Fin 2) × ℝ =>
      (Real.sqrt (1 + q.2 ^ 2))⁻¹) ?_ ?_
  · exact ((contDiff_const.add (contDiff_snd.pow 2)).sqrt fun q => by positivity).inv
      fun q => by positivity
  · rw [contDiff_euclidean]
    intro i
    fin_cases i
    exacts [h1 0, h1 1, contDiff_snd]

theorem contDiffAt_sliceBack {u : EuclideanSpace ℝ (Fin 3)} (h : u 2 ^ 2 < 1) :
    ContDiffAt ℝ ∞ sliceBack u := by
  have hc : ∀ i, ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => v i) u := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  have hr : ContDiffAt ℝ ∞
      (fun v : EuclideanSpace ℝ (Fin 3) => (Real.sqrt (1 - v 2 ^ 2))⁻¹) u :=
    ((contDiffAt_const.sub ((hc 2).pow 2)).sqrt (by linarith)).inv
      (Real.sqrt_pos.2 (by linarith)).ne'
  refine ContDiffAt.prodMk (contDiffAt_euclidean.2 fun i => ?_) ?_
  · fin_cases i
    · simpa [sliceBack, div_eq_mul_inv] using (hc 0).mul hr
    · simpa [sliceBack, div_eq_mul_inv] using (hc 1).mul hr
  · simpa [sliceBack, div_eq_mul_inv] using (hc 2).mul hr

/-- The disc times the line as the ball without its poles. -/
def slice (p : ClosedBall 2 × ℝ) : ClosedBall 3 :=
  ClosedBall.mk (slicePoint (p.1.val, p.2)) (norm_slicePoint_le p.1.norm_val_le)

theorem val_slice (p : ClosedBall 2 × ℝ) : (slice p).val = slicePoint (p.1.val, p.2) := rfl

theorem contMDiff_prodVal :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
      fun p : ClosedBall 2 × ℝ => (p.1.val, p.2) :=
  (ClosedBall.contMDiff_val.comp contMDiff_fst).prodMk_space contMDiff_snd

theorem contMDiff_slice : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ slice :=
  ClosedBall.contMDiff_mk (contDiff_slicePoint.comp_contMDiff contMDiff_prodVal) _

theorem isOpenEmbedding_slice : Topology.IsOpenEmbedding slice := by
  let U : Set (ClosedBall 3) := {q | q.val 2 ^ 2 < 1}
  have hU : IsOpen U := isOpen_lt
    (((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      ClosedBall.continuous_val).pow 2) continuous_const
  have hback : Continuous fun q : U => sliceBack q.1.val :=
    continuous_iff_continuousAt.2 fun q =>
      (contDiffAt_sliceBack q.2).continuousAt.comp (f := fun q : U => q.1.val)
        (ClosedBall.continuous_val.comp continuous_subtype_val).continuousAt
  let e : ClosedBall 2 × ℝ ≃ₜ U :=
    { toFun := fun p => ⟨slice p, sq_slicePoint_two_lt _⟩
      invFun := fun q => (ClosedBall.mk (sliceBack q.1.val).1
        (norm_sliceBack_le q.2 q.1.norm_val_le), (sliceBack q.1.val).2)
      left_inv := fun p => by
        simp only [val_slice, sliceBack_slicePoint]
        exact Prod.ext (ClosedBall.ext rfl) rfl
      right_inv := fun q => Subtype.ext (ClosedBall.ext (slicePoint_sliceBack q.2))
      continuous_toFun := contMDiff_slice.continuous.subtype_mk _
      continuous_invFun := ((continuous_fst.comp hback).subtype_mk _).prodMk
        (continuous_snd.comp hback) }
  exact hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- The slices, the line reparametrised by `t ↦ c + σ t`. -/
def sliceMap (σ c : ℝ) (p : ClosedBall 2 × ℝ) : ClosedBall 3 :=
  slice (p.1, c + σ * p.2)

theorem contMDiff_sliceMap (σ c : ℝ) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (sliceMap σ c) :=
  contMDiff_slice.comp (contMDiff_fst.prodMk
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).comp_contMDiff contMDiff_snd))

theorem isOpenEmbedding_sliceMap {σ : ℝ} (hσ : σ ≠ 0) (c : ℝ) :
    Topology.IsOpenEmbedding (sliceMap σ c) :=
  isOpenEmbedding_slice.comp ((Homeomorph.refl (ClosedBall 2)).prodCongr
    ((Homeomorph.mulLeft₀ σ hσ).trans (Homeomorph.addLeft c))).isOpenEmbedding

theorem bijective_mfderiv_sliceMap {σ : ℝ} (hσ : σ ≠ 0) (c : ℝ) (p : ClosedBall 2 × ℝ) :
    Function.Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (sliceMap σ c) p) := by
  let A : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun q => (q.1, (q.2 - c) / σ)
  have hA : ContDiff ℝ ∞ A := contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).div_const σ)
  set g : ClosedBall 3 → EuclideanSpace ℝ (Fin 2) × ℝ := fun q => A (sliceBack q.val)
  have hg : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) g (sliceMap σ c p) :=
    ((show ContDiffAt ℝ ∞ (A ∘ sliceBack) (sliceMap σ c p).val from hA.contDiffAt.comp _
      (contDiffAt_sliceBack (sq_slicePoint_two_lt _))).comp_contMDiffAt
      (ClosedBall.contMDiff_val (sliceMap σ c p))).mdifferentiableAt (by simp)
  have hgs : g ∘ sliceMap σ c = fun q : ClosedBall 2 × ℝ => (q.1.val, q.2) := by
    funext q
    simp [g, A, sliceMap, val_slice, sliceBack_slicePoint, hσ]
  set L := mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (sliceMap σ c) p
  have hs : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (sliceMap σ c) p :=
    (contMDiff_sliceMap σ c p).mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun q => (g q).1)
      (sliceMap σ c p) :=
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).differentiableAt).comp_mdifferentiableAt hg
  have h2 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => (g q).2) (sliceMap σ c p) :=
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).differentiableAt).comp_mdifferentiableAt hg
  have hfst : (fun q => (g q).1) ∘ sliceMap σ c =
      (ClosedBall.val : ClosedBall 2 → _) ∘ Prod.fst :=
    funext fun q => congrArg Prod.fst (congrFun hgs q)
  have hsnd : (fun q => (g q).2) ∘ sliceMap σ c = Prod.snd :=
    funext fun q => congrArg Prod.snd (congrFun hgs q)
  have e1 := mfderiv_comp p h1 hs
  have e2 := mfderiv_comp p h2 hs
  rw [hfst, mfderiv_comp p ((ClosedBall.contMDiff_val p.1).mdifferentiableAt (by simp))
    mdifferentiableAt_fst, mfderiv_fst] at e1
  rw [hsnd, mfderiv_snd] at e2
  have hinj : Function.Injective L := by
    intro a a' h
    refine Prod.ext ((ClosedBall.bijective_mvfderiv_val p.1).1 ?_) ?_
    · exact (congrArg (fun T => T a) e1).trans ((congrArg
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun q => (g q).1) (sliceMap σ c p)) h).trans
        (congrArg (fun T => T a') e1).symm)
    · exact (congrArg (fun T => T a) e2).trans ((congrArg
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => (g q).2) (sliceMap σ c p)) h).trans
        (congrArg (fun T => T a') e2).symm)
  refine ⟨hinj, ?_⟩
  let L' : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := L.toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L') (by simp)).1 hinj

/-- The height of the image of a tangent vector under the slices depends only on its component
along the line. -/
theorem mvfderiv_sliceMap_height (σ c : ℝ) (x : ClosedBall 2)
    (a : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (x, (0 : ℝ))) :
    (mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) (sliceMap σ c (x, 0))
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (sliceMap σ c) (x, 0) a)) 2 =
      σ * ((Real.sqrt (1 + c ^ 2))⁻¹ / (1 + c ^ 2)) *
        (show EuclideanSpace ℝ (Fin 2) × ℝ from a).2 := by
  let π₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hs : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (sliceMap σ c) (x, (0 : ℝ)) :=
    (contMDiff_sliceMap σ c _).mdifferentiableAt (by simp)
  have hv := (ClosedBall.contMDiff_val (sliceMap σ c (x, 0))).mdifferentiableAt (n := ∞) (by simp)
  have hπ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) π₂
      (sliceMap σ c (x, 0)).val := π₂.differentiableAt.mdifferentiableAt
  have e := mfderiv_comp (x, (0 : ℝ)) (hπ.comp _ hv) hs
  rw [mfderiv_comp (sliceMap σ c (x, 0)) hπ hv, mfderiv_eq_fderiv, π₂.fderiv] at e
  let f : ℝ → ℝ := fun t => (c + σ * t) / Real.sqrt (1 + (c + σ * t) ^ 2)
  have hfun : (π₂ ∘ ClosedBall.val) ∘ sliceMap σ c = f ∘ Prod.snd := funext fun q =>
    slicePoint_apply_two (q.1.val, c + σ * q.2)
  have hf : HasDerivAt f (σ * ((Real.sqrt (1 + c ^ 2))⁻¹ / (1 + c ^ 2))) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => c + σ * t) σ 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add c |>.congr_deriv (by simp)
    have h4 : HasDerivAt (fun t : ℝ => Real.sqrt (1 + (c + σ * t) ^ 2))
        (2 * c * σ / (2 * Real.sqrt (1 + c ^ 2))) 0 := by
      have h5 : HasDerivAt (fun t : ℝ => 1 + (c + σ * t) ^ 2) (2 * c * σ) 0 :=
        ((h1.pow 2).const_add 1).congr_deriv (by simp)
      exact (h5.sqrt (by positivity)).congr_deriv (by simp)
    refine (h1.div h4 (Real.sqrt_ne_zero'.2 (by positivity))).congr_deriv ?_
    simp only [mul_zero, add_zero]
    have h2 : Real.sqrt (1 + c ^ 2) ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (by positivity)
    have h3 : Real.sqrt (1 + c ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
    field_simp
    rw [h2]
    ring
  rw [hfun, mfderiv_comp (x, (0 : ℝ)) hf.differentiableAt.mdifferentiableAt mdifferentiableAt_snd,
    mfderiv_snd, mfderiv_eq_fderiv, hf.hasFDerivAt.fderiv] at e
  refine (congrArg (fun L => L a) e).symm.trans ?_
  exact (ContinuousLinearMap.toSpanSingleton_apply (R₁ := ℝ) (σ * ((Real.sqrt (1 + c ^ 2))⁻¹ /
    (1 + c ^ 2))) (show EuclideanSpace ℝ (Fin 2) × ℝ from a).2).trans
      (mul_comm (show EuclideanSpace ℝ (Fin 2) × ℝ from a).2 _)

/-- The point of the unit circle over a boundary point of the disc. -/
theorem exists_circle_eq {x : ClosedBall 2} (hx : ‖x.val‖ = 1) :
    ∃ z : Circle, x.val = !₂[(z : ℂ).re, (z : ℂ).im] := by
  have h : x.val 0 ^ 2 + x.val 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) x.val
    simpa [hx, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using this.symm
  refine ⟨⟨⟨x.val 0, x.val 1⟩, ?_⟩, ?_⟩
  · simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm]
    rw [Complex.norm_eq_sqrt_sq_add_sq, h, Real.sqrt_one]
  · ext i
    fin_cases i <;> rfl

/-- The boundary point of the disc over a point of the unit circle. -/
def rimPoint (z : Circle) : ClosedBall 2 :=
  ClosedBall.mk !₂[(z : ℂ).re, (z : ℂ).im] (by
    have h : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe]; ring
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, h])

theorem slice_rimPoint (z : Circle) (t : ℝ) : slice (rimPoint z, t) = band (z, t) :=
  ClosedBall.ext (by simp [slice, band, slicePoint, bandPoint, rimPoint])

theorem norm_slice_eq_one_iff (p : ClosedBall 2 × ℝ) :
    ‖(slice p).val‖ = 1 ↔ ‖p.1.val‖ = 1 := by
  have h := norm_sq_slicePoint (p.1.val, p.2)
  rw [← val_slice, eq_div_iff (by positivity)] at h
  refine ⟨fun e => ?_, fun e => ?_⟩ <;> simp only [e] at h
  · nlinarith [norm_nonneg p.1.val]
  · have h1 : ‖(slice p).val‖ ^ 2 = 1 :=
      mul_right_cancel₀ (show (1 : ℝ) + p.2 ^ 2 ≠ 0 by positivity) (by rw [h]; ring)
    nlinarith [norm_nonneg (slice p).val]

/-- The points of the slice at height `c` on the sphere are those of the band. -/
theorem slice_mem_sphere {x : ClosedBall 2} {c : ℝ} (h : ‖(slice (x, c)).val‖ = 1) :
    ∃ z : Circle, slice (x, c) = band (z, c) := by
  obtain ⟨z, hz⟩ := exists_circle_eq ((norm_slice_eq_one_iff (x, c)).1 h)
  exact ⟨z, by rw [← slice_rimPoint, show x = rimPoint z from ClosedBall.ext hz]⟩

/-- A point of the sphere other than the poles lies on the band. -/
theorem exists_band_eq_of_sq_lt {q : ClosedBall 3} (hq : ‖q.val‖ = 1) (h : q.val 2 ^ 2 < 1) :
    ∃ p, band p = q := by
  let x : ClosedBall 2 := ClosedBall.mk (sliceBack q.val).1 (norm_sliceBack_le h q.norm_val_le)
  have e : slice (x, (sliceBack q.val).2) = q := ClosedBall.ext (slicePoint_sliceBack h)
  obtain ⟨z, hz⟩ := slice_mem_sphere (e.symm ▸ hq)
  exact ⟨(z, _), hz.symm.trans e⟩

end Sutured.Test
