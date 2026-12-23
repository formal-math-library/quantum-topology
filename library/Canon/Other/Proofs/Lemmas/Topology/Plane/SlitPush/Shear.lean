import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Shears of the plane along the real axis

A shear moves each point along the real axis by a function of the point. Where it keeps the order
on the lines its derivative is invertible, and it is a bijection when it is one on each line.

## Main definitions

* `Canon.SlitPush.shear`

## Main results

* `Canon.SlitPush.bijective_fderiv_shear`, `Canon.SlitPush.bijective_shear`
-/

noncomputable section

open Set Function Topology

open scoped ContDiff

namespace Canon.SlitPush

/-- The shear that moves each point along the real axis by `q`. -/
def shear (q : ℂ → ℝ) (ζ : ℂ) : ℂ := ζ + (q ζ : ℂ)

variable {q : ℂ → ℝ} {ζ : ℂ}

@[simp] theorem shear_re : (shear q ζ).re = ζ.re + q ζ := by simp [shear]

@[simp] theorem shear_im : (shear q ζ).im = ζ.im := by simp [shear]

/-- A point of zero shift is kept. -/
theorem shear_of_eq_zero (h : q ζ = 0) : shear q ζ = ζ := by simp [shear, h]

/-- A shear by a smooth shift is smooth. -/
theorem contDiffAt_shear (h : ContDiffAt ℝ ∞ q ζ) : ContDiffAt ℝ ∞ (shear q) ζ :=
  contDiffAt_id.add (Complex.ofRealCLM.contDiff.contDiffAt.comp ζ h)

/-- The derivative of a shear. -/
theorem hasFDerivAt_shear (h : DifferentiableAt ℝ q ζ) :
    HasFDerivAt (shear q) (ContinuousLinearMap.id ℝ ℂ + Complex.ofRealCLM.comp (fderiv ℝ q ζ)) ζ :=
  (hasFDerivAt_id ζ).add (Complex.ofRealCLM.hasFDerivAt.comp ζ h.hasFDerivAt)

/-- On the real axis the derivative of a shear is the stretch along it. -/
theorem fderiv_shear_ofReal (h : DifferentiableAt ℝ q ζ) (t : ℝ) :
    fderiv ℝ (shear q) ζ (t : ℂ) = ((t * (1 + fderiv ℝ q ζ 1) : ℝ) : ℂ) := by
  have e : fderiv ℝ q ζ (t : ℂ) = t * fderiv ℝ q ζ 1 := by
    rw [show (t : ℂ) = t • (1 : ℂ) by rw [Complex.real_smul, mul_one], map_smul, smul_eq_mul]
  rw [(hasFDerivAt_shear h).fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.coe_comp,
    comp_apply, Complex.ofRealCLM_apply, e]
  push_cast
  ring

/-- A shear that keeps the order on the lines has invertible derivative. -/
theorem bijective_fderiv_shear (h : DifferentiableAt ℝ q ζ) (hpos : 0 < 1 + fderiv ℝ q ζ 1) :
    Bijective (fderiv ℝ (shear q) ζ) := by
  rw [(hasFDerivAt_shear h).fderiv]
  set L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ + Complex.ofRealCLM.comp (fderiv ℝ q ζ)
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun z hz => ?_
    simp only [L, add_apply, ContinuousLinearMap.coe_comp, comp_apply,
      ContinuousLinearMap.coe_id', id_eq, Complex.ofRealCLM_apply] at hz
    have him : z.im = 0 := by simpa using congrArg Complex.im hz
    have hz' : z = z.re • (1 : ℂ) := by apply Complex.ext <;> simp [him]
    have hre : z.re + fderiv ℝ q ζ z = 0 := by simpa using congrArg Complex.re hz
    rw [hz', map_smul, smul_eq_mul] at hre
    simp only [Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one] at hre
    have : z.re * (1 + fderiv ℝ q ζ 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact Complex.ext h0 him
    · linarith
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩

/-- The derivative along the real axis of a function of the plane. -/
theorem hasDerivAt_line {u v : ℝ} (h : DifferentiableAt ℝ q ⟨u, v⟩) :
    HasDerivAt (fun t : ℝ => q ⟨t, v⟩) (fderiv ℝ q ⟨u, v⟩ 1) u := by
  have hl : HasDerivAt (fun t : ℝ => (⟨t, v⟩ : ℂ)) 1 u := by
    have e : (fun t : ℝ => (⟨t, v⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + (v : ℂ) * Complex.I := by
      funext t; apply Complex.ext <;> simp
    rw [e]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((v : ℂ) * Complex.I)
  exact h.hasFDerivAt.comp_hasDerivAt u hl

/-- A line on which the shift moves a bounded part and keeps the order is mapped onto itself in
increasing order. -/
theorem strictMono_line {v : ℝ} (hd : ∀ u, DifferentiableAt ℝ q ⟨u, v⟩)
    (hpos : ∀ u, 0 < 1 + fderiv ℝ q ⟨u, v⟩ 1) {R : ℝ} (hR : ∀ u, R ≤ |u| → q ⟨u, v⟩ = 0) :
    StrictMono (fun u : ℝ => u + q ⟨u, v⟩) ∧ Bijective (fun u : ℝ => u + q ⟨u, v⟩) := by
  set g : ℝ → ℝ := fun u => u + q ⟨u, v⟩
  have hg : ∀ u, HasDerivAt g (1 + fderiv ℝ q ⟨u, v⟩ 1) u := fun u =>
    (hasDerivAt_id' u).add (hasDerivAt_line (hd u))
  have hm : StrictMono g := strictMono_of_hasDerivAt_pos hg hpos
  refine ⟨hm, hm.injective, fun y => ?_⟩
  have hc : Continuous g := continuous_iff_continuousAt.2 fun u => (hg u).continuousAt
  set M := |R| + |y| + 1
  have hM : R ≤ M ∧ 0 < M :=
    ⟨by linarith [le_abs_self R, abs_nonneg y], by positivity⟩
  have h1 : g (-M) = -M := by simp [g, hR (-M) (by rw [abs_neg, abs_of_pos hM.2]; exact hM.1)]
  have h2 : g M = M := by simp [g, hR M (by rw [abs_of_pos hM.2]; exact hM.1)]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -M ≤ M by linarith [hM.2])
    hc.continuousOn (show y ∈ Icc (g (-M)) (g M) by
      rw [h1, h2]; constructor <;> linarith [abs_nonneg R, neg_abs_le y, le_abs_self y])
  exact ⟨x, hx⟩

/-- A shear that is a bijection on each line is a bijection. -/
theorem bijective_shear (h : ∀ v, Bijective fun u : ℝ => u + q ⟨u, v⟩) : Bijective (shear q) := by
  refine ⟨fun ζ ξ e => ?_, fun y => ?_⟩
  · have him : ζ.im = ξ.im := by simpa using congrArg Complex.im e
    refine Complex.ext ((h ζ.im).1 ?_) him
    have e' : ζ.re + q ⟨ζ.re, ζ.im⟩ = ξ.re + q ⟨ξ.re, ξ.im⟩ := by simpa using congrArg Complex.re e
    rw [← him] at e'
    exact e'
  · obtain ⟨u, hu⟩ := (h y.im).2 y.re
    exact ⟨⟨u, y.im⟩, Complex.ext (by simpa using hu) (by simp)⟩

end Canon.SlitPush

end
